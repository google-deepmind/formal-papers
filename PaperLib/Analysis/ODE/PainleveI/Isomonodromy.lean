module

public import PaperLib.Analysis.ODE.PainleveI.StokesMultipliers
public import PaperLib.Analysis.ODE.PainleveI.IsomonodromyDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Isomonodromic Invariance of Painlevé I Stokes Multipliers

This module proves that along any holomorphic solution $y(x)$ of the complex Painlevé I equation
$y'' = 6 y^2 - x$ on an open set $U \subseteq \mathbb{C}$, the canonical Stokes solutions
$\Psi_k(\lambda; x)$ satisfy the Jimbo–Miwa–Ueno deformation equation
$\partial_x \Psi_k(0; x) = B(0; y(x)) \Psi_k(0; x)$, and consequently every Stokes multiplier
$s_k(x, y(x), y'(x))$ is locally constant on $U$ (and constant on every connected open $U$).

## Main results

- `hasDerivAt_stokesSolution_zero`: for any holomorphic Painlevé I solution $y$ on an open set $U$
  and $x_0 \in U$,
  $\partial_x \Psi_k(0; x)\big|_{x = x_0} = B(0; y(x_0)) \Psi_k(0; x_0)$.
- `hasDerivAt_stokesMult_zero`: $\partial_x s_k(x, y(x), y'(x)) = 0$ at every $x_0 \in U$.
- `stokesMult_const_of_isComplexPainleveIOn`: on any connected open set $U$, the Stokes
  multipliers $s_k(x, y(x), y'(x))$ are independent of $x \in U$.

## References

- A. A. Kapaev, *Asymptotic behavior of the solutions of the Painlevé equation of the first
  kind*, Differential Equations **24** (1988), no. 10, 1107–1115.
- A. A. Kapaev and A. V. Kitaev, *Connection formulae for the first Painlevé transcendent in
  the complex domain*, Lett. Math. Phys. **27** (1993), no. 4, 243–252 (MR1223209).
- M. Jimbo, T. Miwa, and K. Ueno, *Monodromy preserving deformation of linear ordinary
  differential equations with rational coefficients. I*, Physica D **2** (1981), 306–352.
- A. S. Fokas, A. R. Its, A. A. Kapaev, and V. Yu. Novokshenov, *Painlevé Transcendents: The
  Riemann–Hilbert Approach*, Mathematical Surveys and Monographs, vol. 128, AMS, 2006.
-/

open Complex Filter MeasureTheory Set Topology

namespace PaperLib.Analysis.PainleveI

public section

/-! ### 1. Operator-Norm Differentiability of the Ray Volterra Family -/

section OperatorDeriv

private lemma stokesRay_op_snd_diff_le {R₀ Q_rem η : ℝ} {h : ℂ} {q₂x q₂₀ q₂' : ℝ → ℂ}
    {g : RaySpace} {r : Ici (0 : ℝ)}
    (hR₀_pos : 0 < R₀) (hQ_nn : 0 ≤ Q_rem) (hη_pos : 0 < η) :
    let w : ℝ → ℂ := fun s ↦ (((R₀ + s) ^ (5 / 4 : ℝ) : ℝ) : ℂ)
    IntegrableOn (fun s ↦ (w s)⁻¹ * q₂x s * (g (clampNonneg s)).1) (Ioi (r : ℝ)) →
    IntegrableOn (fun s ↦ (w s)⁻¹ * q₂₀ s * (g (clampNonneg s)).1) (Ioi (r : ℝ)) →
    IntegrableOn (fun s ↦ (w s)⁻¹ * q₂' s * (g (clampNonneg s)).1) (Ioi (r : ℝ)) →
    (∀ {s : ℝ}, 0 ≤ s → ‖q₂x s - q₂₀ s - h * q₂' s‖ ≤ Q_rem * η * ‖h‖) →
    ‖(-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂x s * (g (clampNonneg s)).1) -
      (-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂₀ s * (g (clampNonneg s)).1) -
      h * (-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂' s * (g (clampNonneg s)).1)‖ ≤
    Q_rem * (R₀ ^ (1 - (5 / 4 : ℝ)) / (5 / 4 - 1)) * η * ‖h‖ * ‖g‖ := by
  intro w hi2x hi20 hi2' hq_bd
  have hr : (0 : ℝ) ≤ r := r.property
  have hpow54 := integral_Ioi_add_rpow_neg hR₀_pos (show (1 : ℝ) < 5 / 4 by norm_num)
  have hsub1 : IntegrableOn (fun a ↦ (w a)⁻¹ * q₂x a * (g (clampNonneg a)).1 -
      (w a)⁻¹ * q₂₀ a * (g (clampNonneg a)).1) (Ioi (r : ℝ)) := hi2x.sub hi20
  have hcomb : (-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂x s * (g (clampNonneg s)).1) -
      (-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂₀ s * (g (clampNonneg s)).1) -
      h * (-∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂' s * (g (clampNonneg s)).1) =
      -∫ s in Ioi (r : ℝ), (w s)⁻¹ * (q₂x s - q₂₀ s - h * q₂' s) * (g (clampNonneg s)).1 := by
    have hsub : (∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂x s * (g (clampNonneg s)).1) -
        (∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂₀ s * (g (clampNonneg s)).1) -
        h * (∫ s in Ioi (r : ℝ), (w s)⁻¹ * q₂' s * (g (clampNonneg s)).1) =
        ∫ s in Ioi (r : ℝ), (w s)⁻¹ * (q₂x s - q₂₀ s - h * q₂' s) * (g (clampNonneg s)).1 := by
      rw [← integral_const_mul, ← integral_sub hi2x hi20, ← integral_sub hsub1 (hi2'.const_mul h)]
      apply setIntegral_congr_fun measurableSet_Ioi; intro s _; ring
    linear_combination -hsub
  rw [hcomb, norm_neg]
  have hdom : IntegrableOn (fun s ↦ Q_rem * η * ‖h‖ * ‖g‖ * (R₀ + s) ^ (-(5 / 4 : ℝ)))
      (Ioi (r : ℝ)) := (hpow54.1.mono_set (Ioi_subset_Ioi hr)).const_mul _
  have hlhs : IntegrableOn (fun s ↦
      ‖(w s)⁻¹ * (q₂x s - q₂₀ s - h * q₂' s) * (g (clampNonneg s)).1‖) (Ioi (r : ℝ)) :=
    IntegrableOn.congr_fun ((hi2x.sub hi20).sub (hi2'.const_mul h)).norm
      (fun s _ ↦ by simp only [Pi.sub_apply]; congr 1; ring) measurableSet_Ioi
  calc ‖∫ s in Ioi (r : ℝ), (w s)⁻¹ * (q₂x s - q₂₀ s - h * q₂' s) * (g (clampNonneg s)).1‖
    _ ≤ ∫ s in Ioi (r : ℝ), ‖(w s)⁻¹ * (q₂x s - q₂₀ s - h * q₂' s) * (g (clampNonneg s)).1‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioi (r : ℝ), Q_rem * η * ‖h‖ * ‖g‖ * (R₀ + s) ^ (-(5 / 4 : ℝ)) := by
        refine setIntegral_mono_on hlhs hdom measurableSet_Ioi fun s hs ↦ ?_
        have hs0 : 0 ≤ s := le_trans hr hs.out.le
        dsimp only [w]
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_neg (by linarith)]
        have hnn : 0 ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
        calc (R₀ + s) ^ (-(5 / 4 : ℝ)) * ‖q₂x s - q₂₀ s - h * q₂' s‖ * ‖(g (clampNonneg s)).1‖
          _ ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) * (Q_rem * η * ‖h‖) * ‖g‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hq_bd hs0) hnn)
                (le_trans (norm_fst_le _) (g.norm_coe_le_norm _)) (norm_nonneg _)
                (mul_nonneg hnn (by positivity))
          _ = _ := by ring
    _ ≤ ∫ s in Ioi (0 : ℝ), Q_rem * η * ‖h‖ * ‖g‖ * (R₀ + s) ^ (-(5 / 4 : ℝ)) :=
        setIntegral_mono_set (hpow54.1.const_mul _)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hs.out]) _))
          (Filter.Eventually.of_forall fun _ hs ↦ Ioi_subset_Ioi hr hs)
    _ = Q_rem * (R₀ ^ (1 - (5 / 4 : ℝ)) / (5 / 4 - 1)) * η * ‖h‖ * ‖g‖ := by
        rw [integral_const_mul, hpow54.2]; ring

/-- Operator-norm Fréchet differentiability of the weighted Volterra ray family `K` at `x₀`. -/
private lemma hasDerivAt_stokesRay_op_aux {y : ℂ → ℂ} {x₀ : ℂ} (k : ℤ) {R₀ : ℝ}
    {K : ℂ → (RaySpace →L[ℂ] RaySpace)} {K' : RaySpace →L[ℂ] RaySpace}
    (hy_d1 : HasDerivAt y (deriv y x₀) x₀)
    (hy_d2 : HasDerivAt (deriv y) (6 * (y x₀) ^ 2 - x₀) x₀)
    (hy_d3 : HasDerivAt (fun x ↦ 6 * (y x) ^ 2 - x) (12 * y x₀ * deriv y x₀ - 1) x₀)
    (hR₀_x₀ : stokesRadius x₀ (y x₀) (deriv y x₀) ≤ R₀)
    (hR₀_ev : ∀ᶠ x in 𝓝 x₀, stokesRadius x (y x) (deriv y x) ≤ R₀) :
    let y₀ : ℂ := y x₀
    let yp₀ : ℂ := deriv y x₀
    let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
    let yppp₀ : ℂ := 12 * y₀ * yp₀ - 1
    let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
    let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
    let u : ℂ → ℝ → ℂ := fun x r ↦ stokesU k (y x) (γ r)
    let φ : ℂ → ℝ → ℂ := fun x r ↦ laxPhase (y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
    let q₁ : ℂ → ℝ → ℂ := fun x r ↦
      stokesDir k * laxQPlus (y x) (deriv y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
    let q₂ : ℂ → ℝ → ℂ := fun x r ↦
      stokesDir k * laxQMinus (y x) (deriv y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
    let φ' : ℝ → ℂ := fun r ↦ -(u x₀ r) ^ 2 + yp₀ * ypp₀ / (u x₀ r) ^ 2
    let q₁' : ℝ → ℂ := fun r ↦
      stokesDir k * (ypp₀ - yppp₀ / (2 * (u x₀ r) ^ 2) +
        ypp₀ * yp₀ / (2 * (u x₀ r) ^ 6) + yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
    let q₂' : ℝ → ℂ := fun r ↦
      stokesDir k * (ypp₀ + yppp₀ / (2 * (u x₀ r) ^ 2) -
        ypp₀ * yp₀ / (2 * (u x₀ r) ^ 6) + yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
    let a₁ : ℝ → ℂ := fun r ↦ (w r : ℂ) * Complex.exp (2 * φ x₀ r) * (2 * φ' r)
    let a₂ : ℝ → ℂ := fun r ↦ (w r : ℂ) * Complex.exp (2 * φ x₀ r)
    let f₁ : ℝ → ℂ := fun s ↦ Complex.exp (-2 * φ x₀ s) * q₁ x₀ s
    let f₂ : ℝ → ℂ := fun s ↦ Complex.exp (-2 * φ x₀ s) * (q₁' s - 2 * φ' s * q₁ x₀ s)
    let hK'₂ : ℝ → ℂ := fun s ↦ (w s : ℂ)⁻¹ * q₂' s
    (∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ → ∀ (g : RaySpace) (r : Ici (0 : ℝ)),
      (K x g r).1 = -((w r : ℂ) * Complex.exp (2 * φ x r) *
        ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ x s) * q₁ x s * (g (clampNonneg s)).2) ∧
      (K x g r).2 = -∫ s in Ioi (r : ℝ), (w s : ℂ)⁻¹ * q₂ x s * (g (clampNonneg s)).1) →
    (∀ (g : RaySpace) (r : Ici (0 : ℝ)),
      (K' g r).1 = -(a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
        a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2))) →
    (∀ (g : RaySpace) (r : Ici (0 : ℝ)),
      (K' g r).2 = -∫ s in Ioi (r : ℝ), hK'₂ s * (g (clampNonneg s)).1) →
    ContinuousOn γ (Ici 0) →
    ContinuousOn (fun r : ℝ ↦ (w r : ℂ)) (Ici 0) →
    (∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ → ContinuousOn (u x) (Ici 0)) →
    ContinuousOn f₁ (Ici 0) →
    ContinuousOn f₂ (Ici 0) →
    ContinuousOn hK'₂ (Ici 0) →
    IntegrableOn f₁ (Ioi 0) →
    IntegrableOn f₂ (Ioi 0) →
    IntegrableOn hK'₂ (Ioi 0) →
    (∀ {r s : ℝ}, 0 ≤ r → r ≤ s →
      ‖φ' r - φ' s‖ ≤ 2 * (2 + ‖yp₀ * ypp₀‖) * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r)) →
    HasDerivAt K K' x₀ := by
  intro y₀ yp₀ ypp₀ yppp₀ w γ u φ q₁ q₂ φ' q₁' q₂' a₁ a₂ f₁ f₂ hK'₂
    hK_eval hK'_eval1 hK'_eval2 hγ_cont hw_cont hu_cont hf₁_c hf₂_c hhK'₂_c
    hf₁_int hf₂_int hhK'₂_int hφ'_diff
  have hR₀_ge16 : 16 ≤ R₀ := le_trans (stokesRadius_ge_16 x₀ y₀ yp₀) hR₀_x₀
  have hR₀_pos : 0 < R₀ := by linarith
  let M₀ : ℝ := ‖yp₀‖ + ‖ypp₀‖ + 2
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [norm_nonneg yp₀, norm_nonneg ypp₀]
  let C_φ' : ℝ := 2 + ‖yp₀ * ypp₀‖
  have hC_φ'_pos : 0 < C_φ' := by dsimp [C_φ']; linarith [norm_nonneg (yp₀ * ypp₀)]
  have hpow54 := integral_Ioi_add_rpow_neg hR₀_pos (show (1 : ℝ) < 5 / 4 by norm_num)
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hadd0 : Tendsto (fun h : ℂ ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    simpa using (tendsto_const_nhds (x := x₀)).add (tendsto_id (x := 𝓝 (0 : ℂ)))
  have hR₀_h : ∀ᶠ h in 𝓝 (0 : ℂ), stokesRadius (x₀ + h) (y (x₀ + h)) (deriv y (x₀ + h)) ≤ R₀ :=
    hadd0.eventually hR₀_ev
  let Ly : ℝ := ‖yp₀‖ + 1
  let Lyp : ℝ := ‖ypp₀‖ + 1
  let Lypp : ℝ := ‖yppp₀‖ + 1
  have hLy_pos : 0 < Ly := by dsimp [Ly]; linarith [norm_nonneg yp₀]
  have hLyp_nn : 0 ≤ Lyp := by dsimp [Lyp]; linarith [norm_nonneg ypp₀]
  have hLypp_nn : 0 ≤ Lypp := by dsimp [Lypp]; linarith [norm_nonneg yppp₀]
  have hy_lip : ∀ᶠ h in 𝓝 (0 : ℂ), ‖y (x₀ + h) - y₀‖ ≤ Ly * ‖h‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d1).bound (show (0 : ℝ) < 1 by norm_num)
    refine ho.mono fun h hh ↦ ?_
    have h1 := norm_sub_norm_le (y (x₀ + h) - y₀) (h * yp₀)
    rw [smul_eq_mul] at hh; have h2 := norm_mul h yp₀; dsimp [Ly, y₀]; nlinarith
  have hyp_lip : ∀ᶠ h in 𝓝 (0 : ℂ), ‖deriv y (x₀ + h) - yp₀‖ ≤ Lyp * ‖h‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d2).bound (show (0 : ℝ) < 1 by norm_num)
    refine ho.mono fun h hh ↦ ?_
    have h1 := norm_sub_norm_le (deriv y (x₀ + h) - yp₀) (h * ypp₀)
    rw [smul_eq_mul] at hh; have h2 := norm_mul h ypp₀; dsimp [Lyp, yp₀]; nlinarith
  have hypp_lip : ∀ᶠ h in 𝓝 (0 : ℂ),
      ‖(6 * (y (x₀ + h)) ^ 2 - (x₀ + h)) - ypp₀‖ ≤ Lypp * ‖h‖ := by
    have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d3).bound (show (0 : ℝ) < 1 by norm_num)
    refine ho.mono fun h hh ↦ ?_
    have h1 := norm_sub_norm_le ((6 * (y (x₀ + h)) ^ 2 - (x₀ + h)) - ypp₀) (h * yppp₀)
    rw [smul_eq_mul] at hh; have h2 := norm_mul h yppp₀; dsimp [Lypp, ypp₀]; nlinarith
  let C_Δ : ℝ := 2 + 4 * ‖ypp₀‖ * Ly + 64 * Ly ^ 2 + 12 * ‖y₀‖ * Ly ^ 2 + 6 * Ly ^ 2
  let C_rem : ℝ := 2 * Ly + 4 * ‖ypp₀‖ + 16 * ‖ypp₀‖ * ‖yp₀‖ * Ly +
    64 * Ly ^ 2 + 12 * ‖y₀‖ * Ly ^ 2 + 6 * Ly ^ 2
  let M_x : ℝ := M₀ + Lyp + Lypp
  let L_q : ℝ := Lyp + Lypp + 4 * ‖ypp₀‖ * Ly + Ly
  let Q_rem : ℝ := 2 + 2 * ‖yppp₀‖ * Ly + 4 * ‖ypp₀‖ +
    16 * ‖ypp₀‖ * ‖yp₀‖ * Ly + 4 * ‖yp₀‖ * Ly
  let S₁ : ℝ := 8 * C_Δ ^ 2 * M_x + C_rem * M_x + C_φ' * L_q + Q_rem
  let S₂ : ℝ := Q_rem * (R₀ ^ (1 - (5 / 4 : ℝ)) / (5 / 4 - 1))
  have hC_Δ_nn : 0 ≤ C_Δ := by dsimp only [C_Δ]; positivity
  have hC_rem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
  have hM_x_nn : 0 ≤ M_x := by dsimp only [M_x]; positivity
  have hL_q_nn : 0 ≤ L_q := by dsimp only [L_q]; positivity
  have hQ_rem_nn : 0 ≤ Q_rem := by dsimp only [Q_rem]; positivity
  have hS₁_nn : 0 ≤ S₁ := by dsimp only [S₁]; positivity
  have hS₂_nn : 0 ≤ S₂ := by dsimp only [S₂]; positivity
  let η : ℝ := min (ε / (max S₁ S₂ + 1)) (min (1 / (4 * C_Δ + 4)) 1)
  have hη_pos : 0 < η := lt_min (div_pos hε (by linarith [le_max_left S₁ S₂]))
    (lt_min (div_pos zero_lt_one (by linarith)) zero_lt_one)
  have hη_bd : η ≤ 1 / (4 * C_Δ + 4) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le1 : η ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hS₁η : S₁ * η ≤ ε := by
    have h1 : η ≤ ε / (max S₁ S₂ + 1) := min_le_left _ _
    have h2 : S₁ ≤ max S₁ S₂ + 1 := by linarith [le_max_left S₁ S₂]
    calc S₁ * η ≤ S₁ * (ε / (max S₁ S₂ + 1)) := mul_le_mul_of_nonneg_left h1 hS₁_nn
      _ ≤ (max S₁ S₂ + 1) * (ε / (max S₁ S₂ + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hS₂η : S₂ * η ≤ ε := by
    have h1 : η ≤ ε / (max S₁ S₂ + 1) := min_le_left _ _
    have h2 : S₂ ≤ max S₁ S₂ + 1 := by linarith [le_max_right S₁ S₂]
    calc S₂ * η ≤ S₂ * (ε / (max S₁ S₂ + 1)) := mul_le_mul_of_nonneg_left h1 hS₂_nn
      _ ≤ (max S₁ S₂ + 1) * (ε / (max S₁ S₂ + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hy_o : ∀ᶠ h in 𝓝 (0 : ℂ), ‖y (x₀ + h) - y₀ - h * yp₀‖ ≤ η * ‖h‖ := by
    simpa [smul_eq_mul, y₀, yp₀] using (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d1).bound hη_pos
  have hyp_o : ∀ᶠ h in 𝓝 (0 : ℂ), ‖deriv y (x₀ + h) - yp₀ - h * ypp₀‖ ≤ η * ‖h‖ := by
    simpa [smul_eq_mul, yp₀, ypp₀] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d2).bound hη_pos
  have hypp_o : ∀ᶠ h in 𝓝 (0 : ℂ),
      ‖(6 * (y (x₀ + h)) ^ 2 - (x₀ + h)) - ypp₀ - h * yppp₀‖ ≤ η * ‖h‖ := by
    simpa [smul_eq_mul, ypp₀, yppp₀] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hy_d3).bound hη_pos
  have hh_small : ∀ᶠ h in 𝓝 (0 : ℂ), ‖h‖ ≤ η := by
    have hball : Metric.ball (0 : ℂ) η ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hη_pos
    exact Filter.mem_of_superset hball fun h hh ↦ (mem_ball_zero_iff.mp hh).le
  filter_upwards [hR₀_h, hy_lip, hyp_lip, hypp_lip, hy_o, hyp_o, hypp_o, hh_small] with
    h hRx hyl hypl hyppl hyo hypo hyppo hhη
  set x := x₀ + h
  have hq_bd := fun {s : ℝ} (hs : 0 ≤ s) ↦
    stokesRay_q_diff_bounds k hRx hR₀_x₀ hLy_pos.le hη_pos hhη hyl hypl hyppl hyo hypo hyppo hs
  have hη4 : η ≤ 1 / 4 := by
    calc η ≤ 1 / (4 * C_Δ + 4) := hη_bd
      _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh1 : ‖h‖ ≤ 1 := le_trans hhη hη_le1
  have hph_bd := fun {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) ↦
    stokesRay_phase_diff_bounds k rfl hRx hR₀_x₀ hLy_pos.le hη_pos hη4 hh1 hhη hyl hyo hr hrs
  have hM_q1x : ∀ s ≥ 0, ‖q₁ x s‖ ≤ M_x := fun s hs ↦ by
    have h1 : ‖q₁ x s‖ ≤ ‖deriv y x‖ + ‖6 * (y x) ^ 2 - x‖ + 2 :=
      (stokes_ray_q_norm_le (x := x) (y := y x) (yp := deriv y x) (R₀ := R₀) k hRx hs).1
    have h2 : ‖deriv y x‖ ≤ ‖yp₀‖ + Lyp := by
      have := norm_sub_norm_le (deriv y x) yp₀
      have := mul_le_of_le_one_right hLyp_nn hh1
      linarith
    have h3 : ‖6 * (y x) ^ 2 - x‖ ≤ ‖ypp₀‖ + Lypp := by
      have := norm_sub_norm_le (6 * (y x) ^ 2 - x) ypp₀
      have := mul_le_of_le_one_right hLypp_nn hh1
      linarith
    dsimp [M_x, M₀]; linarith
  rw [ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro g
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro r
  have hr : (0 : ℝ) ≤ r := r.property
  have hpos_r : 0 < R₀ + (r : ℝ) := by linarith
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · -- First component bound via stokesRay_kernel_diff_fst_le
    have hK1 := (hK_eval x hRx g r).1
    have hK01 := (hK_eval x₀ hR₀_x₀ g r).1
    have hK'1 := hK'_eval1 g r
    have hg2_c : Continuous (fun s : ℝ ↦ (g (clampNonneg s)).2) :=
      continuous_snd.comp (g.continuous.comp continuous_clampNonneg)
    have hint_x : IntegrableOn (fun s ↦
        Complex.exp (-2 * φ x s) * q₁ x s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      have hc : 0 < 2 * (R₀ + (r : ℝ)) ^ (3 / 2 : ℝ) := by positivity
      have hq_c : ContinuousOn (fun s ↦ q₁ x s) (Ici 0) := by
        have heq : (fun s ↦ q₁ x s) = fun s ↦ stokesDir k *
            (deriv y x - (6 * y x ^ 2 - x) / (2 * (u x s) ^ 2) - 1 / (4 * (γ s + 2 * y x))) := by
          funext s; dsimp [q₁]; rw [laxQPlus_def]
        rw [heq]
        exact continuousOn_const.mul
          ((continuousOn_const.sub (continuousOn_const.div
            (continuousOn_const.mul ((hu_cont x hRx).pow 2))
            fun s hs ↦ mul_ne_zero two_ne_zero
              (pow_ne_zero 2 (stokesU_ne_zero k (stokesRay_geom_bounds k hRx hs).2.2.1)))).sub
            (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
              fun s hs ↦ mul_ne_zero (by norm_num) (stokesRay_geom_bounds k hRx hs).2.2.1))
      have hφ_c : ContinuousOn (fun s ↦ φ x s) (Ici 0) := by
        have heq : (fun s ↦ φ x s) = fun s ↦ (u x s) ^ 2 *
            ((4 / 5 : ℂ) * (γ s + 2 * y x) ^ 2 - 4 * y x * (γ s + 2 * y x) +
              (6 * y x ^ 2 - x)) := by funext s; exact laxPhase_def _ _ _ _
        rw [heq]
        exact ((hu_cont x hRx).pow 2).mul
          (((continuousOn_const.mul ((hγ_cont.add continuousOn_const).pow 2)).sub
            (continuousOn_const.mul (hγ_cont.add continuousOn_const))).add continuousOn_const)
      refine ((integral_Ioi_exp_neg_sub (r := (r : ℝ)) hc).1.const_mul
        (Real.exp (-2 * (φ x r).re) * M_x * ‖g‖)).mono'
        ((((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_c)).mul hq_c).mul
          hg2_c.continuousOn).mono (fun s hs ↦ le_trans hr hs.out.le)
          |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hrs : (r : ℝ) ≤ s := hs.out.le
      have hs0 : 0 ≤ s := le_trans hr hrs
      rw [norm_mul, norm_mul, Complex.norm_exp, show (-2 * φ x s).re = -2 * (φ x s).re by simp]
      have hph := stokes_ray_phase_re_sub_le (x := x) (y := y x) (yp := deriv y x) (R₀ := R₀)
        k hRx hr hrs
      have hexp_le : Real.exp (-2 * (φ x s).re) ≤
          Real.exp (-2 * (φ x r).re) *
            Real.exp (-(2 * (R₀ + (r : ℝ)) ^ (3 / 2 : ℝ)) * (s - r)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [φ, γ] at hph ⊢; linarith
      calc Real.exp (-2 * (φ x s).re) * ‖q₁ x s‖ * ‖(g (clampNonneg s)).2‖
        _ ≤ (Real.exp (-2 * (φ x r).re) *
              Real.exp (-(2 * (R₀ + (r : ℝ)) ^ (3 / 2 : ℝ)) * (s - r))) * M_x * ‖g‖ := by
            gcongr
            · exact hM_q1x s hs0
            · exact le_trans (norm_snd_le _) (g.norm_coe_le_norm _)
        _ = _ := by ring
    have hint_0 : IntegrableOn (fun s ↦ f₁ s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      exact ((hf₁_int.mono_set (Ioi_subset_Ioi hr)).norm.const_mul ‖g‖).mono'
        (((hf₁_c.mul hg2_c.continuousOn).mono
          (fun s hs ↦ le_trans hr hs.out.le)).aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [norm_mul, mul_comm ‖g‖]
            exact mul_le_mul_of_nonneg_left
              (le_trans (norm_snd_le _) (g.norm_coe_le_norm _)) (norm_nonneg _))
    have hint_f2 : IntegrableOn (fun s ↦ f₂ s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      exact ((hf₂_int.mono_set (Ioi_subset_Ioi hr)).norm.const_mul ‖g‖).mono'
        (((hf₂_c.mul hg2_c.continuousOn).mono
          (fun s hs ↦ le_trans hr hs.out.le)).aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [norm_mul, mul_comm ‖g‖]
            exact mul_le_mul_of_nonneg_left
              (le_trans (norm_snd_le _) (g.norm_coe_le_norm _)) (norm_nonneg _))
    let ker : ℝ → ℂ := fun s ↦
      Complex.exp (2 * (φ x r - φ x s)) * q₁ x s -
      Complex.exp (2 * (φ x₀ r - φ x₀ s)) * q₁ x₀ s -
      h * Complex.exp (2 * (φ x₀ r - φ x₀ s)) * (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s)
    have hi1 : IntegrableOn (fun s ↦
        Complex.exp (2 * (φ x r - φ x s)) * q₁ x s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      refine IntegrableOn.congr_fun (hint_x.const_mul (Complex.exp (2 * φ x r))) (fun s _ ↦ ?_)
        measurableSet_Ioi
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; ring
    have hi2 : IntegrableOn (fun s ↦
        Complex.exp (2 * (φ x₀ r - φ x₀ s)) * q₁ x₀ s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      refine IntegrableOn.congr_fun (hint_0.const_mul (Complex.exp (2 * φ x₀ r))) (fun s _ ↦ ?_)
        measurableSet_Ioi
      dsimp only [f₁]; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; ring
    have hi3 : IntegrableOn (fun s ↦
        h * Complex.exp (2 * (φ x₀ r - φ x₀ s)) *
          (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) * (g (clampNonneg s)).2) (Ioi (r : ℝ)) := by
      refine IntegrableOn.congr_fun
        (((hint_0.const_mul (a₁ r)).add (hint_f2.const_mul (a₂ r))).const_mul ((w r : ℂ)⁻¹ * h))
        (fun s _ ↦ ?_) measurableSet_Ioi
      have hw_ne : (w r : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hpos_r (5 / 4 : ℝ)).ne'
      dsimp only [a₁, a₂, f₁, f₂]
      have hexp_eq : Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s) =
          Complex.exp (2 * (φ x₀ r - φ x₀ s)) := by rw [← Complex.exp_add]; congr 1; ring
      calc (w r : ℂ)⁻¹ * h *
            ((w r : ℂ) * Complex.exp (2 * φ x₀ r) * (2 * φ' r) *
                (Complex.exp (-2 * φ x₀ s) * q₁ x₀ s * (g (clampNonneg s)).2) +
              (w r : ℂ) * Complex.exp (2 * φ x₀ r) *
                (Complex.exp (-2 * φ x₀ s) * (q₁' s - 2 * φ' s * q₁ x₀ s) *
                  (g (clampNonneg s)).2))
        _ = ((w r : ℂ)⁻¹ * (w r : ℂ)) * h *
            (Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s)) *
            (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) * (g (clampNonneg s)).2 := by ring
        _ = _ := by rw [inv_mul_cancel₀ hw_ne, one_mul, hexp_eq]
    have hker_int : IntegrableOn (fun s ↦ ker s * (g (clampNonneg s)).2) (Ioi (r : ℝ)) :=
      IntegrableOn.congr_fun ((hi1.sub hi2).sub hi3) (fun s _ ↦ by dsimp [ker]; ring)
        measurableSet_Ioi
    have hcomb : ((K x - K x₀ - h • K') g r).1 =
        -((w r : ℂ) * ∫ s in Ioi (r : ℝ), ker s * (g (clampNonneg s)).2) := by
      change (K x g r).1 - (K x₀ g r).1 - h * (K' g r).1 = _
      rw [hK1, hK01, hK'1]
      have h1 : (w r : ℂ) * Complex.exp (2 * φ x r) *
          ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ x s) * q₁ x s * (g (clampNonneg s)).2 =
          (w r : ℂ) * ∫ s in Ioi (r : ℝ),
            Complex.exp (2 * (φ x r - φ x s)) * q₁ x s * (g (clampNonneg s)).2 := by
        rw [mul_assoc, ← integral_const_mul]
        congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp only
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; ring
      have h2 : (w r : ℂ) * Complex.exp (2 * φ x₀ r) *
          ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ x₀ s) * q₁ x₀ s * (g (clampNonneg s)).2 =
          (w r : ℂ) * ∫ s in Ioi (r : ℝ),
            Complex.exp (2 * (φ x₀ r - φ x₀ s)) * q₁ x₀ s * (g (clampNonneg s)).2 := by
        rw [mul_assoc, ← integral_const_mul]
        congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp only
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add]; congr 3; ring
      have h3 : h * (a₁ r * (∫ s in Ioi (r : ℝ), f₁ s * (g (clampNonneg s)).2) +
          a₂ r * (∫ s in Ioi (r : ℝ), f₂ s * (g (clampNonneg s)).2)) =
          (w r : ℂ) * ∫ s in Ioi (r : ℝ),
            h * Complex.exp (2 * (φ x₀ r - φ x₀ s)) *
              (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) * (g (clampNonneg s)).2 := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hint_0.const_mul _) (hint_f2.const_mul _), ← integral_const_mul,
          ← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi; intro s _
        dsimp [a₁, a₂, f₁, f₂]
        have hexp_eq : Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s) =
            Complex.exp (2 * (φ x₀ r - φ x₀ s)) := by rw [← Complex.exp_add]; congr 1; ring
        calc h * ((w r : ℂ) * Complex.exp (2 * φ x₀ r) * (2 * φ' r) *
              (Complex.exp (-2 * φ x₀ s) * q₁ x₀ s * (g (clampNonneg s)).2) +
            (w r : ℂ) * Complex.exp (2 * φ x₀ r) *
              (Complex.exp (-2 * φ x₀ s) * (q₁' s - 2 * φ' s * q₁ x₀ s) *
                (g (clampNonneg s)).2))
          _ = (w r : ℂ) * (h * (Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s)) *
              (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) * (g (clampNonneg s)).2) := by ring
          _ = _ := by rw [hexp_eq]
      rw [h1, h2, mul_neg, h3]
      have hsub1 : IntegrableOn (fun s ↦
          Complex.exp (2 * (φ x r - φ x s)) * q₁ x s * (g (clampNonneg s)).2 -
          Complex.exp (2 * (φ x₀ r - φ x₀ s)) * q₁ x₀ s * (g (clampNonneg s)).2)
          (Ioi (r : ℝ)) := hi1.sub hi2
      have hsub_int : (∫ s in Ioi (r : ℝ),
            Complex.exp (2 * (φ x r - φ x s)) * q₁ x s * (g (clampNonneg s)).2) -
          (∫ s in Ioi (r : ℝ),
            Complex.exp (2 * (φ x₀ r - φ x₀ s)) * q₁ x₀ s * (g (clampNonneg s)).2) -
          (∫ s in Ioi (r : ℝ), h * Complex.exp (2 * (φ x₀ r - φ x₀ s)) *
            (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) * (g (clampNonneg s)).2) =
          ∫ s in Ioi (r : ℝ), ker s * (g (clampNonneg s)).2 := by
        rw [← integral_sub hi1 hi2, ← integral_sub hsub1 hi3]
        apply setIntegral_congr_fun measurableSet_Ioi; intro s _; dsimp [ker]; ring
      rw [← hsub_int]; ring
    rw [hcomb, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos_r.le _)]
    have hfst := stokesRay_kernel_diff_fst_le hR₀_ge16 hr hη_pos hη_bd hhη
      hC_Δ_nn hC_rem_nn hC_φ'_pos.le hM_x_nn hL_q_nn hQ_rem_nn (norm_nonneg g)
      (φx := φ x) (φ₀ := φ x₀) (φ' := φ') (q₁x := q₁ x) (q₁₀ := q₁ x₀) (q₁' := q₁')
      (g₂ := fun s ↦ (g (clampNonneg s)).2)
      (fun s hrs ↦ by
        have hph := stokes_ray_phase_re_sub_le (x := x₀) (y := y₀) (yp := yp₀)
          (R₀ := R₀) k hR₀_x₀ hr hrs
        dsimp only [φ, u, γ, y₀] at hph ⊢; linarith)
      (fun s hrs ↦ (hph_bd hr hrs).1)
      (fun s hrs ↦ (hph_bd hr hrs).2)
      (fun s hrs ↦ by
        rw [norm_mul, Complex.norm_ofNat]
        linarith [hφ'_diff hr hrs])
      (fun s hrs ↦ hM_q1x s (le_trans hr hrs))
      (fun s hrs ↦ (hq_bd (le_trans hr hrs)).1)
      (fun s hrs ↦ (hq_bd (le_trans hr hrs)).2.1)
      (fun s _ ↦ le_trans (norm_snd_le _) (g.norm_coe_le_norm _))
      hker_int
    calc (R₀ + (r : ℝ)) ^ (5 / 4 : ℝ) * ‖∫ s in Ioi (r : ℝ), ker s * (g (clampNonneg s)).2‖
      _ ≤ S₁ * η * ‖h‖ * ‖g‖ := hfst
      _ ≤ ε * ‖h‖ * ‖g‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS₁η (norm_nonneg _)) (norm_nonneg _)
  · -- Second component bound via stokesRay_op_snd_diff_le
    have hg1_c : Continuous (fun s : ℝ ↦ (g (clampNonneg s)).1) :=
      continuous_fst.comp (g.continuous.comp continuous_clampNonneg)
    have hq2_int : ∀ x', stokesRadius x' (y x') (deriv y x') ≤ R₀ →
        IntegrableOn (fun s ↦ (w s : ℂ)⁻¹ * q₂ x' s * (g (clampNonneg s)).1) (Ioi (r : ℝ)) := by
      intro x' hRx'
      have hq2_c : ContinuousOn (fun s ↦ q₂ x' s) (Ici 0) := by
        have heq : (fun s ↦ q₂ x' s) = fun s ↦ stokesDir k *
            (deriv y x' + (6 * y x' ^ 2 - x') / (2 * (u x' s) ^ 2) -
              1 / (4 * (γ s + 2 * y x'))) := by funext s; dsimp [q₂]; rw [laxQMinus_def]
        rw [heq]
        exact continuousOn_const.mul
          ((continuousOn_const.add (continuousOn_const.div
            (continuousOn_const.mul ((hu_cont x' hRx').pow 2))
            fun s hs ↦ mul_ne_zero two_ne_zero
              (pow_ne_zero 2 (stokesU_ne_zero k (stokesRay_geom_bounds k hRx' hs).2.2.1)))).sub
            (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
              fun s hs ↦ mul_ne_zero (by norm_num) (stokesRay_geom_bounds k hRx' hs).2.2.1))
      refine (((hpow54.1.mono_set (Ioi_subset_Ioi hr)).const_mul
        ((‖deriv y x'‖ + ‖6 * (y x') ^ 2 - x'‖ + 2) * ‖g‖))).mono'
        ((((hw_cont.inv₀ fun s hs ↦ by
              exact_mod_cast (Real.rpow_pos_of_pos (by linarith [hs.out]) _).ne').mul hq2_c).mul
          hg1_c.continuousOn).mono (fun s hs ↦ le_trans hr hs.out.le)
          |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := le_trans hr hs.out.le
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.rpow_neg (by linarith)]
      have hqn : ‖q₂ x' s‖ ≤ ‖deriv y x'‖ + ‖6 * (y x') ^ 2 - x'‖ + 2 :=
        (stokes_ray_q_norm_le (x := x') (y := y x') (yp := deriv y x') (R₀ := R₀) k hRx' hs0).2
      have hg1 : ‖(g (clampNonneg s)).1‖ ≤ ‖g‖ :=
        le_trans (norm_fst_le _) (g.norm_coe_le_norm _)
      have hq_nn : 0 ≤ ‖deriv y x'‖ + ‖6 * (y x') ^ 2 - x'‖ + 2 := by
        linarith [norm_nonneg (deriv y x'), norm_nonneg (6 * (y x') ^ 2 - x')]
      calc (R₀ + s) ^ (-(5 / 4 : ℝ)) * ‖q₂ x' s‖ * ‖(g (clampNonneg s)).1‖
        _ ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) * (‖deriv y x'‖ + ‖6 * (y x') ^ 2 - x'‖ + 2) * ‖g‖ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hqn (Real.rpow_nonneg (by linarith) _))
              hg1 (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) hq_nn)
        _ = _ := by ring
    have hi2' : IntegrableOn (fun s ↦ hK'₂ s * (g (clampNonneg s)).1) (Ioi (r : ℝ)) :=
      ((hhK'₂_int.mono_set (Ioi_subset_Ioi hr)).norm.const_mul ‖g‖).mono'
        (((hhK'₂_c.mul hg1_c.continuousOn).mono
          (fun s hs ↦ le_trans hr hs.out.le)).aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [norm_mul, mul_comm ‖g‖]
            exact mul_le_mul_of_nonneg_left
              (le_trans (norm_fst_le _) (g.norm_coe_le_norm _)) (norm_nonneg _))
    change ‖(K x g r).2 - (K x₀ g r).2 - h * (K' g r).2‖ ≤ _
    rw [(hK_eval x hRx g r).2, (hK_eval x₀ hR₀_x₀ g r).2, hK'_eval2 g r]
    exact le_trans
      (stokesRay_op_snd_diff_le hR₀_pos hQ_rem_nn hη_pos (hq2_int x hRx) (hq2_int x₀ hR₀_x₀)
        hi2' fun hs0 ↦ (hq_bd hs0).2.2)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hS₂η (norm_nonneg _)) (norm_nonneg _))

/-- Construct the local family of weighted Volterra ray operators $K(x)$ along ray $k$
starting at $R_0 = \mathrm{stokesRadius}(x_0, y(x_0), y'(x_0)) + 1$, prove that $K$ is
complex-differentiable at $x_0$ in operator norm, establish tail-vanishing of the second
component of $K(x_0)$ and $K'$, and relate the fixed point to `stokesSolution`. -/
private lemma exists_stokesRay_op_hasDerivAt {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (k : ℤ) :
    let R₀ : ℝ := stokesRadius x₀ (y x₀) (deriv y x₀) + 1
    let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
    let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
    ∃ (K : ℂ → (RaySpace →L[ℂ] RaySpace)) (K' : RaySpace →L[ℂ] RaySpace),
      (∀ᶠ x in 𝓝 x₀, ‖K x‖ ≤ 1 / 2) ∧
      ‖K x₀‖ ≤ 1 / 2 ∧
      HasDerivAt K K' x₀ ∧
      (∀ g : RaySpace, Tendsto (fun r : ℝ ↦ (K x₀ g (clampNonneg r)).2) atTop (𝓝 0)) ∧
      (∀ g : RaySpace, Tendsto (fun r : ℝ ↦ (K' g (clampNonneg r)).2) atTop (𝓝 0)) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ (hKx : ‖K x‖ ≤ 1 / 2),
        let g := linResolvent (K x) hKx rayConstOne
        let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
        ∀ r ≥ 1, stokesSolution k x (y x) (deriv y x) (γ r) =
          Complex.exp (-laxPhase (y x) (6 * (y x) ^ 2 - x) (stokesU k (y x) (γ r)) (γ r)) •
            laxGaugeT (stokesU k (y x) (γ r)) (m r)) ∧
      (∀ (hK₀ : ‖K x₀‖ ≤ 1 / 2),
        let g := linResolvent (K x₀) hK₀ rayConstOne
        let m : ℝ → ℂ × ℂ := fun r ↦ ((w r : ℂ)⁻¹ * (g (clampNonneg r)).1, (g (clampNonneg r)).2)
        Tendsto m atTop (𝓝 (0, 1)) ∧
        ∀ r ≥ 0, ‖(m r).1‖ ≤ 2 * (R₀ + r) ^ (-(5 / 4 : ℝ))) := by
  intro R₀ w γ
  let y₀ : ℂ := y x₀
  let yp₀ : ℂ := deriv y x₀
  let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
  let yppp₀ : ℂ := 12 * y₀ * yp₀ - 1
  have hy_d1 : HasDerivAt y yp₀ x₀ :=
    (hy.differentiableOn.differentiableAt (hU.mem_nhds hx₀)).hasDerivAt
  have hy_d2 : HasDerivAt (deriv y) ypp₀ x₀ := by
    have h := ((DifferentiableOn.deriv hy.differentiableOn hU).differentiableAt
      (hU.mem_nhds hx₀)).hasDerivAt
    rwa [hy.deriv_deriv_eq hx₀] at h
  have hy_d3 : HasDerivAt (fun x ↦ 6 * (y x) ^ 2 - x) yppp₀ x₀ := by
    refine (((hy_d1.pow 2).const_mul (6 : ℂ)).sub (hasDerivAt_id x₀)).congr_deriv ?_
    dsimp [yppp₀, y₀, yp₀]; ring
  have hR₀_ge16 : 16 ≤ R₀ := by linarith [stokesRadius_ge_16 x₀ y₀ yp₀]
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_x₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀ := by dsimp [R₀]; linarith
  have hR₀_ev : ∀ᶠ x in 𝓝 x₀, stokesRadius x (y x) (deriv y x) ≤ R₀ := by
    have hcont : ContinuousAt (fun x ↦ stokesRadius x (y x) (deriv y x)) x₀ := by
      have heq : (fun x ↦ stokesRadius x (y x) (deriv y x)) = fun x ↦
          max 16 (max (16 * ‖y x‖ + 1) (max (4 * (‖6 * (y x) ^ 2 - x‖ + 1))
            ((32 * (‖deriv y x‖ + ‖6 * (y x) ^ 2 - x‖ + 2)) ^ (4 : ℕ)))) := by
        funext x; exact stokesRadius_def x (y x) (deriv y x)
      rw [heq]
      have hy_c := hy_d1.continuousAt
      have hyp_c := hy_d2.continuousAt
      have hypp_c := hy_d3.continuousAt
      exact continuousAt_const.max
        (((continuousAt_const.mul hy_c.norm).add continuousAt_const).max
          ((continuousAt_const.mul (hypp_c.norm.add continuousAt_const)).max
            ((continuousAt_const.mul ((hyp_c.norm.add hypp_c.norm).add continuousAt_const)).pow 4)))
    have hlt : stokesRadius x₀ (y x₀) (deriv y x₀) < R₀ := by dsimp [R₀, y₀, yp₀]; linarith
    exact (hcont.eventually (Iio_mem_nhds hlt)).mono fun x hx ↦ hx.le
  let u : ℂ → ℝ → ℂ := fun x r ↦ stokesU k (y x) (γ r)
  let φ : ℂ → ℝ → ℂ := fun x r ↦ laxPhase (y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
  let q₁ : ℂ → ℝ → ℂ := fun x r ↦
    stokesDir k * laxQPlus (y x) (deriv y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
  let q₂ : ℂ → ℝ → ℂ := fun x r ↦
    stokesDir k * laxQMinus (y x) (deriv y x) (6 * (y x) ^ 2 - x) (u x r) (γ r)
  -- Choose the Volterra operator family K(x) from exists_stokesRay_fixedPoint
  let hexists : ∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ → _ :=
    fun x hRx ↦ exists_stokesRay_fixedPoint k x (y x) (deriv y x) hRx
  let K : ℂ → (RaySpace →L[ℂ] RaySpace) := fun x ↦
    if hRx : stokesRadius x (y x) (deriv y x) ≤ R₀ then (hexists x hRx).choose else 0
  have hK_norm : ∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ → ‖K x‖ ≤ 1 / 2 := fun x hRx ↦ by
    dsimp [K]; simp only [hRx, ↓reduceDIte]; exact (hexists x hRx).choose_spec.1
  have hK_eval : ∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ → ∀ (g : RaySpace) (r : Ici (0 : ℝ)),
      (K x g r).1 =
        -((w r : ℂ) * Complex.exp (2 * φ x r) *
          ∫ s in Ioi (r : ℝ), Complex.exp (-2 * φ x s) * q₁ x s * (g (clampNonneg s)).2) ∧
      (K x g r).2 =
        -∫ s in Ioi (r : ℝ), (w s : ℂ)⁻¹ * q₂ x s * (g (clampNonneg s)).1 := fun x hRx ↦ by
    dsimp [K]; simp only [hRx, ↓reduceDIte]; exact (hexists x hRx).choose_spec.2.1
  have hK_x₀ : ‖K x₀‖ ≤ 1 / 2 := hK_norm x₀ hR₀_x₀
  -- Exact x-derivatives of φ, q₁, q₂ at x₀
  let φ' : ℝ → ℂ := fun r ↦ -(u x₀ r) ^ 2 + yp₀ * ypp₀ / (u x₀ r) ^ 2
  let q₁' : ℝ → ℂ := fun r ↦
    stokesDir k * (ypp₀ - yppp₀ / (2 * (u x₀ r) ^ 2) +
      ypp₀ * yp₀ / (2 * (u x₀ r) ^ 6) + yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
  let q₂' : ℝ → ℂ := fun r ↦
    stokesDir k * (ypp₀ + yppp₀ / (2 * (u x₀ r) ^ 2) -
      ypp₀ * yp₀ / (2 * (u x₀ r) ^ 6) + yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
  -- Continuity along Ici 0
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
      continuous_const).continuousOn
  have hw_cont : ContinuousOn (fun r : ℝ ↦ (w r : ℂ)) (Ici 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).rpow_const
        fun r hr ↦ Or.inl (by linarith [hr.out] : (0 : ℝ) < R₀ + r).ne')
  have hu_cont : ∀ x, stokesRadius x (y x) (deriv y x) ≤ R₀ →
      ContinuousOn (fun r : ℝ ↦ u x r) (Ici 0) := fun x hRx ↦ by
    have heq : (fun r : ℝ ↦ u x r) =
        fun r ↦ stokesUPref k * ((stokesDir k)⁻¹ * (γ r + 2 * y x)) ^ (1 / 4 : ℂ) := by
      funext r; exact stokesU_def k (y x) (γ r)
    rw [heq]
    refine continuousOn_const.mul ?_
    intro r hr
    have hw0 : ContinuousWithinAt (fun t : ℝ ↦ (stokesDir k)⁻¹ * (γ t + 2 * y x)) (Ici 0) r :=
      (continuousOn_const.mul (hγ_cont.add continuousOn_const)) r hr
    exact (continuousAt_cpow_const (stokesRay_geom_bounds k hRx hr).2.1).tendsto.comp hw0
  have hu₀_cont : ContinuousOn (fun r : ℝ ↦ u x₀ r) (Ici 0) := hu_cont x₀ hR₀_x₀
  have hu₀_ne : ∀ r ≥ 0, u x₀ r ≠ 0 := fun r hr ↦
    stokesU_ne_zero k (stokesRay_geom_bounds k hR₀_x₀ hr).2.2.1
  have hφ₀_cont : ContinuousOn (fun r : ℝ ↦ φ x₀ r) (Ici 0) := by
    have heq : (fun r ↦ φ x₀ r) = fun r ↦ (u x₀ r) ^ 2 *
        ((4 / 5 : ℂ) * (γ r + 2 * y₀) ^ 2 - 4 * y₀ * (γ r + 2 * y₀) + ypp₀) := by
      funext r; exact laxPhase_def _ _ _ _
    rw [heq]
    exact (hu₀_cont.pow 2).mul
      (((continuousOn_const.mul ((hγ_cont.add continuousOn_const).pow 2)).sub
        (continuousOn_const.mul (hγ_cont.add continuousOn_const))).add continuousOn_const)
  have hφ'_cont : ContinuousOn φ' (Ici 0) :=
    (hu₀_cont.pow 2).neg.add
      (continuousOn_const.div (hu₀_cont.pow 2) fun r hr ↦ pow_ne_zero 2 (hu₀_ne r hr))
  have hq₁₀_cont : ContinuousOn (fun r ↦ q₁ x₀ r) (Ici 0) := by
    have heq : (fun r ↦ q₁ x₀ r) = fun r ↦
        stokesDir k * (yp₀ - ypp₀ / (2 * (u x₀ r) ^ 2) - 1 / (4 * (γ r + 2 * y₀))) := by
      funext r; dsimp [q₁, y₀, yp₀, ypp₀]; rw [laxQPlus_def]
    rw [heq]
    exact continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 2))
        fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu₀_ne r hr)))).sub
        (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
          fun r hr ↦ mul_ne_zero (by norm_num) (stokesRay_geom_bounds k hR₀_x₀ hr).2.2.1))
  have hq₂₀_cont : ContinuousOn (fun r ↦ q₂ x₀ r) (Ici 0) := by
    have heq : (fun r ↦ q₂ x₀ r) = fun r ↦
        stokesDir k * (yp₀ + ypp₀ / (2 * (u x₀ r) ^ 2) - 1 / (4 * (γ r + 2 * y₀))) := by
      funext r; dsimp [q₂, y₀, yp₀, ypp₀]; rw [laxQMinus_def]
    rw [heq]
    exact continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 2))
        fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu₀_ne r hr)))).sub
        (continuousOn_const.div (continuousOn_const.mul (hγ_cont.add continuousOn_const))
          fun r hr ↦ mul_ne_zero (by norm_num) (stokesRay_geom_bounds k hR₀_x₀ hr).2.2.1))
  have hq₁'_cont : ContinuousOn q₁' (Ici 0) :=
    continuousOn_const.mul
      (((continuousOn_const.sub (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 2))
          fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu₀_ne r hr)))).add
        (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 6))
          fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 6 (hu₀_ne r hr)))).add
        (continuousOn_const.div (continuousOn_const.mul ((hγ_cont.add continuousOn_const).pow 2))
          fun r hr ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (stokesRay_geom_bounds k hR₀_x₀ hr).2.2.1)))
  have hq₂'_cont : ContinuousOn q₂' (Ici 0) :=
    continuousOn_const.mul
      (((continuousOn_const.add (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 2))
          fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu₀_ne r hr)))).sub
        (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 6))
          fun r hr ↦ mul_ne_zero two_ne_zero (pow_ne_zero 6 (hu₀_ne r hr)))).add
        (continuousOn_const.div (continuousOn_const.mul ((hγ_cont.add continuousOn_const).pow 2))
          fun r hr ↦ mul_ne_zero two_ne_zero
            (pow_ne_zero 2 (stokesRay_geom_bounds k hR₀_x₀ hr).2.2.1)))
  -- Pointwise bounds on q₁₀, q₂₀, q₁', q₂', φ', and φ' r - φ' s
  let M₀ : ℝ := ‖yp₀‖ + ‖ypp₀‖ + 2
  have hM₀_pos : 0 < M₀ := by positivity
  have hq₀_bd : ∀ r ≥ 0, ‖q₁ x₀ r‖ ≤ M₀ ∧ ‖q₂ x₀ r‖ ≤ M₀ := fun r hr ↦
    stokes_ray_q_norm_le (x := x₀) (y := y₀) (yp := yp₀) (R₀ := R₀) k hR₀_x₀ hr
  let M' : ℝ := ‖ypp₀‖ + ‖yppp₀‖ + ‖ypp₀ * yp₀‖ + ‖yp₀‖ + 1
  have hM'_pos : 0 < M' := by positivity
  have hq'_bd : ∀ r ≥ 0, ‖q₁' r‖ ≤ M' ∧ ‖q₂' r‖ ≤ M' := fun r hr ↦ by
    have g0 := stokesRay_geom_bounds k hR₀_x₀ hr
    have hsq_ge4 : (4 : ℝ) ≤ (R₀ + r) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow,
        show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hu2_ge2 : (2 : ℝ) ≤ ‖u x₀ r ^ 2‖ := by linarith [g0.2.2.2.1]
    have h2u2 : (1 : ℝ) ≤ ‖2 * u x₀ r ^ 2‖ := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    have h2u6 : (1 : ℝ) ≤ ‖2 * u x₀ r ^ 6‖ := by
      rw [norm_mul, Complex.norm_ofNat, show u x₀ r ^ 6 = (u x₀ r ^ 2) ^ 3 by ring, norm_pow]
      have : (2 : ℝ) ^ 3 ≤ ‖u x₀ r ^ 2‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hu2_ge2 3
      linarith
    have hadd_ge4 : (4 : ℝ) ≤ ‖γ r + 2 * y₀‖ := by
      have hu4 : (u x₀ r ^ 2) ^ 2 = γ r + 2 * y₀ := by
        rw [← pow_mul]; exact stokesU_pow_four k g0.2.2.1
      rw [← hu4, norm_pow]; nlinarith
    have h2add2 : (1 : ℝ) ≤ ‖2 * (γ r + 2 * y₀) ^ 2‖ := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]; nlinarith
    have ht1 : ‖yppp₀ / (2 * u x₀ r ^ 2)‖ ≤ ‖yppp₀‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) h2u2
    have ht2 : ‖ypp₀ * yp₀ / (2 * u x₀ r ^ 6)‖ ≤ ‖ypp₀ * yp₀‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) h2u6
    have ht3 : ‖yp₀ / (2 * (γ r + 2 * y₀) ^ 2)‖ ≤ ‖yp₀‖ := by
      rw [norm_div]; exact div_le_self (norm_nonneg _) h2add2
    refine ⟨?_, ?_⟩
    · dsimp [q₁', M']; rw [norm_mul, norm_stokesDir, one_mul]
      have h1 := norm_add_le
        (ypp₀ - yppp₀ / (2 * u x₀ r ^ 2) + ypp₀ * yp₀ / (2 * u x₀ r ^ 6))
        (yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
      have h2 := norm_add_le (ypp₀ - yppp₀ / (2 * u x₀ r ^ 2)) (ypp₀ * yp₀ / (2 * u x₀ r ^ 6))
      have h3 := norm_sub_le ypp₀ (yppp₀ / (2 * u x₀ r ^ 2))
      linarith
    · dsimp [q₂', M']; rw [norm_mul, norm_stokesDir, one_mul]
      have h1 := norm_add_le
        (ypp₀ + yppp₀ / (2 * u x₀ r ^ 2) - ypp₀ * yp₀ / (2 * u x₀ r ^ 6))
        (yp₀ / (2 * (γ r + 2 * y₀) ^ 2))
      have h2 := norm_sub_le (ypp₀ + yppp₀ / (2 * u x₀ r ^ 2)) (ypp₀ * yp₀ / (2 * u x₀ r ^ 6))
      have h3 := norm_add_le ypp₀ (yppp₀ / (2 * u x₀ r ^ 2))
      linarith
  let C_φ' : ℝ := 2 + ‖yp₀ * ypp₀‖
  have hC_φ'_pos : 0 < C_φ' := by positivity
  have hφ'_norm : ∀ r ≥ 0, ‖φ' r‖ ≤ C_φ' * (R₀ + r) ^ (1 / 2 : ℝ) := fun r hr ↦ by
    have g0 := stokesRay_geom_bounds k hR₀_x₀ hr
    have hsq_ge4 : (4 : ℝ) ≤ (R₀ + r) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow,
        show (4 : ℝ) = Real.sqrt 16 by
          rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hu2_ge1 : (1 : ℝ) ≤ ‖u x₀ r ^ 2‖ := by linarith [g0.2.2.2.1]
    dsimp [φ', C_φ']
    calc ‖-(u x₀ r) ^ 2 + yp₀ * ypp₀ / (u x₀ r) ^ 2‖
      _ ≤ ‖u x₀ r ^ 2‖ + ‖yp₀ * ypp₀ / u x₀ r ^ 2‖ := by
          have h1 := norm_add_le (-(u x₀ r) ^ 2) (yp₀ * ypp₀ / (u x₀ r) ^ 2)
          rwa [norm_neg] at h1
      _ ≤ 2 * (R₀ + r) ^ (1 / 2 : ℝ) + ‖yp₀ * ypp₀‖ := by
          rw [norm_div]; linarith [g0.2.2.2.2, div_le_self (norm_nonneg (yp₀ * ypp₀)) hu2_ge1]
      _ ≤ 2 * (R₀ + r) ^ (1 / 2 : ℝ) + ‖yp₀ * ypp₀‖ * (R₀ + r) ^ (1 / 2 : ℝ) := by
          nlinarith [norm_nonneg (yp₀ * ypp₀)]
      _ = (2 + ‖yp₀ * ypp₀‖) * (R₀ + r) ^ (1 / 2 : ℝ) := by ring
  have hφ'_diff : ∀ {r s : ℝ}, 0 ≤ r → r ≤ s →
      ‖φ' r - φ' s‖ ≤ 2 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) := by
    intro r s hr hrs
    have hpos_r : 0 < R₀ + r := by linarith
    have hφ'_d : ∀ t ∈ uIcc r s, HasDerivAt φ'
        (stokesDir k * (-(1 / (2 * u x₀ t ^ 2)) - yp₀ * ypp₀ / (2 * u x₀ t ^ 6))) t := by
      intro t ht
      rw [uIcc_of_le hrs] at ht
      have ht0 : 0 ≤ t := le_trans hr ht.1
      have g0 := stokesRay_geom_bounds k hR₀_x₀ ht0
      have hγ_d : HasDerivAt γ (stokesDir k) t := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ ((R₀ + τ : ℝ) : ℂ)) 1 t := by
          simpa using ((hasDerivAt_id' t).const_add R₀).ofReal_comp
        simpa [γ] using h1.mul_const (stokesDir k)
      have hu_d : HasDerivAt (fun τ ↦ u x₀ τ)
          (stokesDir k * u x₀ t / (4 * (γ t + 2 * y₀))) t :=
        hasDerivAt_stokesU_comp k y₀ hγ_d g0.2.1
      have hune : u x₀ t ≠ 0 := hu₀_ne t ht0
      have hu4 : u x₀ t ^ 4 = γ t + 2 * y₀ := stokesU_pow_four k g0.2.2.1
      have hu2_d : HasDerivAt (fun τ ↦ (u x₀ τ) ^ 2) (stokesDir k / (2 * u x₀ t ^ 2)) t := by
        refine (hu_d.pow 2).congr_deriv ?_
        rw [← hu4]; field_simp [hune]; ring
      have hinv_d : HasDerivAt (fun τ ↦ yp₀ * ypp₀ / (u x₀ τ) ^ 2)
          (-(yp₀ * ypp₀ * (stokesDir k / (2 * u x₀ t ^ 2))) / (u x₀ t ^ 2) ^ 2) t := by
        have h1 := (hu2_d.inv (pow_ne_zero 2 hune)).const_mul (yp₀ * ypp₀)
        have heq : (fun τ ↦ yp₀ * ypp₀ / (u x₀ τ) ^ 2) =
            fun τ ↦ yp₀ * ypp₀ * ((u x₀ τ) ^ 2)⁻¹ := by
          funext τ; rw [div_eq_mul_inv]
        rw [heq]
        refine h1.congr_deriv ?_; field_simp [hune]
      refine (hu2_d.neg.add hinv_d).congr_deriv ?_
      field_simp [hune]; ring
    have hcont : ContinuousOn (fun t ↦
        stokesDir k * (-(1 / (2 * u x₀ t ^ 2)) - yp₀ * ypp₀ / (2 * u x₀ t ^ 6))) (uIcc r s) := by
      rw [uIcc_of_le hrs]
      have hsub : Icc r s ⊆ Ici (0 : ℝ) := fun t ht ↦ le_trans hr ht.1
      exact (continuousOn_const.mul
        (((continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 2))
            fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu₀_ne t ht))).neg).sub
          (continuousOn_const.div (continuousOn_const.mul (hu₀_cont.pow 6))
            fun t ht ↦ mul_ne_zero two_ne_zero (pow_ne_zero 6 (hu₀_ne t ht))))).mono hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ'_d hcont.intervalIntegrable
    have heq : φ' r - φ' s = -(∫ t in r..s,
        stokesDir k * (-(1 / (2 * u x₀ t ^ 2)) - yp₀ * ypp₀ / (2 * u x₀ t ^ 6))) := by
      rw [hftc]; ring
    rw [heq, norm_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ stokesDir k * (-(1 / (2 * u x₀ t ^ 2)) - yp₀ * ypp₀ / (2 * u x₀ t ^ 6)))
      (C := 2 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ))) (a := r) (b := s)
      (fun t ht ↦ by
        rw [uIoc_of_le hrs] at ht
        have ht0 : 0 ≤ t := le_trans hr ht.1.le
        have g0 := stokesRay_geom_bounds k hR₀_x₀ ht0
        have hu2_lo : (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ) ≤ ‖u x₀ t ^ 2‖ :=
          le_trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hpos_r.le (by linarith [ht.1]) (by norm_num)) (by norm_num))
            g0.2.2.2.1
        have hu2_ge1 : (1 : ℝ) ≤ ‖u x₀ t ^ 2‖ := by
          have h4 : (4 : ℝ) ≤ (R₀ + t) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow,
              show (4 : ℝ) = Real.sqrt 16 by
                rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            exact Real.sqrt_le_sqrt (by linarith)
          linarith [g0.2.2.2.1]
        have hu6_lo : (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ) ≤ ‖u x₀ t ^ 6‖ := by
          have hnp : ‖(u x₀ t ^ 2) ^ 2‖ = ‖u x₀ t ^ 2‖ ^ 2 := norm_pow _ 2
          rw [show u x₀ t ^ 6 = u x₀ t ^ 2 * (u x₀ t ^ 2) ^ 2 by ring, norm_mul, hnp]
          have h1 : (1 : ℝ) ≤ ‖u x₀ t ^ 2‖ ^ 2 := by nlinarith
          calc (1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ)
            _ = ((1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ)) * 1 := (mul_one _).symm
            _ ≤ ‖u x₀ t ^ 2‖ * ‖u x₀ t ^ 2‖ ^ 2 :=
                mul_le_mul hu2_lo h1 zero_le_one (norm_nonneg _)
        rw [norm_mul, norm_stokesDir, one_mul]
        have h1 : ‖-(1 / (2 * u x₀ t ^ 2))‖ ≤ (R₀ + r) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
            Real.rpow_neg hpos_r.le, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : ‖yp₀ * ypp₀ / (2 * u x₀ t ^ 6)‖ ≤ ‖yp₀ * ypp₀‖ * (R₀ + r) ^ (-(1 / 2 : ℝ)) := by
          rw [norm_div, norm_mul (2 : ℂ), Complex.norm_ofNat, Real.rpow_neg hpos_r.le,
            ← div_eq_mul_inv]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (by linarith)
        refine le_trans (norm_sub_le _ _) ?_
        calc ‖-(1 / (2 * u x₀ t ^ 2))‖ + ‖yp₀ * ypp₀ / (2 * u x₀ t ^ 6)‖
          _ ≤ (1 + ‖yp₀ * ypp₀‖) * (R₀ + r) ^ (-(1 / 2 : ℝ)) := by linarith
          _ ≤ 2 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ)) := by
              dsimp [C_φ']; nlinarith [Real.rpow_pos_of_pos hpos_r (-(1 / 2 : ℝ)),
                norm_nonneg (yp₀ * ypp₀)])
    simpa [abs_of_nonneg (sub_nonneg.mpr hrs)] using hbd
  -- Build the derivative operator K' via mkRayOp2
  let a₁ : ℝ → ℂ := fun r ↦ (w r : ℂ) * Complex.exp (2 * φ x₀ r) * (2 * φ' r)
  let a₂ : ℝ → ℂ := fun r ↦ (w r : ℂ) * Complex.exp (2 * φ x₀ r)
  let f₁ : ℝ → ℂ := fun s ↦ Complex.exp (-2 * φ x₀ s) * q₁ x₀ s
  let f₂ : ℝ → ℂ := fun s ↦ Complex.exp (-2 * φ x₀ s) * (q₁' s - 2 * φ' s * q₁ x₀ s)
  let hK'₂ : ℝ → ℂ := fun s ↦ (w s : ℂ)⁻¹ * q₂' s
  have ha₁_c : ContinuousOn a₁ (Ici 0) :=
    (hw_cont.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ₀_cont))).mul
      (continuousOn_const.mul hφ'_cont)
  have ha₂_c : ContinuousOn a₂ (Ici 0) :=
    hw_cont.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ₀_cont))
  have hf₁_c : ContinuousOn f₁ (Ici 0) :=
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ₀_cont)).mul hq₁₀_cont
  have hf₂_c : ContinuousOn f₂ (Ici 0) :=
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ₀_cont)).mul
      (hq₁'_cont.sub ((continuousOn_const.mul hφ'_cont).mul hq₁₀_cont))
  have hhK'₂_c : ContinuousOn hK'₂ (Ici 0) :=
    (hw_cont.inv₀ fun r hr ↦ by
      exact_mod_cast (Real.rpow_pos_of_pos (by linarith [hr.out]) _).ne').mul hq₂'_cont
  have hre_0 : ∀ s ≥ 0, (φ x₀ 0).re - (φ x₀ s).re ≤ -R₀ ^ (3 / 2 : ℝ) * s := fun s hs ↦ by
    have h := stokes_ray_phase_re_sub_le (x := x₀) (y := y₀) (yp := yp₀) (R₀ := R₀)
      k hR₀_x₀ (r := 0) (s := s) le_rfl hs
    simp only [add_zero, sub_zero] at h
    dsimp [φ, u, γ]; simp only [add_zero]; linarith [h]
  have hf₁_int : IntegrableOn f₁ (Ioi 0) := by
    have hc0 : 0 < 2 * R₀ ^ (3 / 2 : ℝ) := by positivity
    refine ((integral_Ioi_exp_neg_sub (r := 0) hc0).1.const_mul
      (Real.exp (-2 * (φ x₀ 0).re) * M₀)).mono'
      ((hf₁_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.out.le
    dsimp [f₁]; rw [norm_mul, Complex.norm_exp, show (-2 * φ x₀ s).re = -2 * (φ x₀ s).re by simp]
    have hexp_le : Real.exp (-2 * (φ x₀ s).re) ≤
        Real.exp (-2 * (φ x₀ 0).re) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hre_0 s hs0]
    calc Real.exp (-2 * (φ x₀ s).re) * ‖q₁ x₀ s‖
      _ ≤ (Real.exp (-2 * (φ x₀ 0).re) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0))) * M₀ :=
          mul_le_mul hexp_le (hq₀_bd s hs0).1 (norm_nonneg _) (by positivity)
      _ = Real.exp (-2 * (φ x₀ 0).re) * M₀ * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0)) := by ring
  have hf₂_int : IntegrableOn f₂ (Ioi 0) := by
    have hc0 : 0 < 2 * R₀ ^ (3 / 2 : ℝ) := by positivity
    have hdom := ((integral_Ioi_exp_neg_sub (r := 0) hc0).1.const_mul
      (Real.exp (-2 * (φ x₀ 0).re) * (M' + 2 * C_φ' * M₀ * R₀))).add
      ((integral_Ioi_mul_exp_neg_sub (r := 0) hc0).1.const_mul
        (Real.exp (-2 * (φ x₀ 0).re) * (2 * C_φ' * M₀)))
    refine hdom.mono'
      ((hf₂_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := hs.out.le
    have hsq_le : (R₀ + s) ^ (1 / 2 : ℝ) ≤ R₀ + s := by
      calc (R₀ + s) ^ (1 / 2 : ℝ) ≤ (R₀ + s) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = R₀ + s := Real.rpow_one _
    dsimp [f₂]; rw [norm_mul, Complex.norm_exp, show (-2 * φ x₀ s).re = -2 * (φ x₀ s).re by simp]
    have hexp_le : Real.exp (-2 * (φ x₀ s).re) ≤
        Real.exp (-2 * (φ x₀ 0).re) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith [hre_0 s hs0]
    have hq_le : ‖q₁' s - 2 * φ' s * q₁ x₀ s‖ ≤ M' + 2 * C_φ' * M₀ * (R₀ + s) := by
      calc ‖q₁' s - 2 * φ' s * q₁ x₀ s‖
        _ ≤ ‖q₁' s‖ + 2 * ‖φ' s‖ * ‖q₁ x₀ s‖ := by
            refine le_trans (norm_sub_le (q₁' s) (2 * φ' s * q₁ x₀ s)) ?_
            have hm : ‖2 * φ' s * q₁ x₀ s‖ = 2 * ‖φ' s‖ * ‖q₁ x₀ s‖ := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat]
            linarith
        _ ≤ M' + 2 * (C_φ' * (R₀ + s) ^ (1 / 2 : ℝ)) * M₀ := by
            gcongr
            · exact (hq'_bd s hs0).1
            · exact hφ'_norm s hs0
            · exact (hq₀_bd s hs0).1
        _ = M' + 2 * C_φ' * M₀ * (R₀ + s) ^ (1 / 2 : ℝ) := by ring
        _ ≤ M' + 2 * C_φ' * M₀ * (R₀ + s) := by gcongr
    calc Real.exp (-2 * (φ x₀ s).re) * ‖q₁' s - 2 * φ' s * q₁ x₀ s‖
      _ ≤ (Real.exp (-2 * (φ x₀ 0).re) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0))) *
          (M' + 2 * C_φ' * M₀ * (R₀ + s)) :=
          mul_le_mul hexp_le hq_le (norm_nonneg _) (by positivity)
      _ = Real.exp (-2 * (φ x₀ 0).re) * (M' + 2 * C_φ' * M₀ * R₀) *
            Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0)) +
          Real.exp (-2 * (φ x₀ 0).re) * (2 * C_φ' * M₀) *
            ((s - 0) * Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * (s - 0))) := by ring
  have hpow54 := integral_Ioi_add_rpow_neg hR₀_pos (show (1 : ℝ) < 5 / 4 by norm_num)
  have hhK'₂_int : IntegrableOn hK'₂ (Ioi 0) := by
    refine (hpow54.1.const_mul M').mono'
      ((hhK'₂_c.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hpos_s : 0 < R₀ + s := by linarith [hs.out]
    dsimp [hK'₂, w]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos_s.le _),
      ← Real.rpow_neg hpos_s.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq'_bd s hs.out.le).2 (Real.rpow_nonneg hpos_s.le _)
  let C₁' : ℝ := C_φ' * M₀ + M'
  let C₂' : ℝ := M' * (R₀ ^ (1 - (5 / 4 : ℝ)) / (5 / 4 - 1))
  have hC₁'_nn : 0 ≤ C₁' := by dsimp [C₁']; positivity
  have hC₂'_nn : 0 ≤ C₂' := by
    dsimp [C₂']
    exact mul_nonneg hM'_pos.le (div_nonneg (Real.rpow_nonneg hR₀_pos.le _) (by norm_num))
  have hC₁'_bd : ∀ r ≥ 0, ∫ s in Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤ C₁' := by
    intro r hr
    have hpos_r : 0 < R₀ + r := by linarith
    let c : ℝ := 2 * (R₀ + r) ^ (3 / 2 : ℝ)
    have hc_pos : 0 < c := by positivity
    have hexp := integral_Ioi_exp_neg_sub (r := r) hc_pos
    have hmul := integral_Ioi_mul_exp_neg_sub (r := r) hc_pos
    have hpt : ∀ s ∈ Ioi r, ‖a₁ r * f₁ s + a₂ r * f₂ s‖ ≤
        w r * (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * ((s - r) * Real.exp (-c * (s - r))) +
          M' * Real.exp (-c * (s - r))) := by
      intro s hs
      have hrs : r ≤ s := hs.out.le
      have hs0 : 0 ≤ s := le_trans hr hrs
      have halg : a₁ r * f₁ s + a₂ r * f₂ s =
          (w r : ℂ) * Complex.exp (2 * (φ x₀ r - φ x₀ s)) *
            (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) := by
        dsimp [a₁, a₂, f₁, f₂]
        have hexp_eq : Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s) =
            Complex.exp (2 * (φ x₀ r - φ x₀ s)) := by rw [← Complex.exp_add]; congr 1; ring
        calc (w r : ℂ) * Complex.exp (2 * φ x₀ r) * (2 * φ' r) *
              (Complex.exp (-2 * φ x₀ s) * q₁ x₀ s) +
            (w r : ℂ) * Complex.exp (2 * φ x₀ r) *
              (Complex.exp (-2 * φ x₀ s) * (q₁' s - 2 * φ' s * q₁ x₀ s))
          _ = (w r : ℂ) * (Complex.exp (2 * φ x₀ r) * Complex.exp (-2 * φ x₀ s)) *
              (2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s) := by ring
          _ = _ := by rw [hexp_eq]
      rw [halg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hpos_r.le _), Complex.norm_exp]
      have hre_le : (2 * (φ x₀ r - φ x₀ s)).re ≤ -c * (s - r) := by
        have h := stokes_ray_phase_re_sub_le (x := x₀) (y := y₀) (yp := yp₀) (R₀ := R₀)
          k hR₀_x₀ hr hrs
        have h2 : (2 * (φ x₀ r - φ x₀ s)).re = 2 * ((φ x₀ r).re - (φ x₀ s).re) := by simp
        rw [h2]; dsimp [c, φ, γ, y₀]; linarith
      have hfac : ‖2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s‖ ≤
          4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) + M' := by
        calc ‖2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s‖
          _ ≤ 2 * ‖φ' r - φ' s‖ * ‖q₁ x₀ s‖ + ‖q₁' s‖ := by
              have h := norm_add_le (2 * (φ' r - φ' s) * q₁ x₀ s) (q₁' s)
              rw [norm_mul, norm_mul, Complex.norm_ofNat] at h; exact h
          _ ≤ 2 * (2 * C_φ' * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r)) * M₀ + M' := by
              gcongr
              · exact hφ'_diff hr hrs
              · exact (hq₀_bd s hs0).1
              · exact (hq'_bd s hs0).1
          _ = 4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) + M' := by ring
      calc w r * Real.exp (2 * (φ x₀ r - φ x₀ s)).re * ‖2 * (φ' r - φ' s) * q₁ x₀ s + q₁' s‖
        _ ≤ w r * (Real.exp (-c * (s - r)) *
            (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (s - r) + M')) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.exp_le_exp.mpr hre_le) hfac (norm_nonneg _) (Real.exp_pos _).le)
              (by positivity)
        _ = _ := by ring
    have hint_dom : IntegrableOn (fun s ↦
        w r * (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * ((s - r) * Real.exp (-c * (s - r))) +
          M' * Real.exp (-c * (s - r)))) (Ioi r) :=
      ((hmul.1.const_mul _).add (hexp.1.const_mul _)).const_mul _
    have hint_lhs : IntegrableOn (fun s ↦ ‖a₁ r * f₁ s + a₂ r * f₂ s‖) (Ioi r) :=
      hint_dom.mono' ((((continuousOn_const.mul hf₁_c).add (continuousOn_const.mul hf₂_c)).norm.mono
        (fun s hs ↦ le_trans hr hs.out.le)).aestronglyMeasurable measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; simpa using hpt s hs)
    have hint_le := setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi hpt
    rw [integral_const_mul, integral_add (hmul.1.const_mul _) (hexp.1.const_mul _),
      integral_const_mul, integral_const_mul, hmul.2, hexp.2] at hint_le
    have hge1 : 1 ≤ R₀ + r := by linarith
    have hterm1 : w r * (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (1 / c ^ 2)) ≤ C_φ' * M₀ := by
      have hc2 : c ^ 2 = 4 * (R₀ + r) ^ (3 : ℝ) := by
        dsimp [c]; rw [mul_pow, ← Real.rpow_natCast ((R₀ + r) ^ _) 2, ← Real.rpow_mul hpos_r.le]
        norm_num
      rw [hc2]
      have hpow : w r * (R₀ + r) ^ (-(1 / 2 : ℝ)) / (R₀ + r) ^ (3 : ℝ) =
          (R₀ + r) ^ (-(9 / 4 : ℝ)) := by
        dsimp [w]; rw [← Real.rpow_add hpos_r, ← Real.rpow_sub hpos_r]; norm_num
      have hle1 : (R₀ + r) ^ (-(9 / 4 : ℝ)) ≤ 1 := by
        calc (R₀ + r) ^ (-(9 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(9 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
          _ = 1 := Real.one_rpow _
      have heq : w r * (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) *
          (1 / (4 * (R₀ + r) ^ (3 : ℝ)))) =
          C_φ' * M₀ * (w r * (R₀ + r) ^ (-(1 / 2 : ℝ)) / (R₀ + r) ^ (3 : ℝ)) := by ring
      rw [heq, hpow]; nlinarith [mul_nonneg hC_φ'_pos.le hM₀_pos.le]
    have hterm2 : w r * (M' * (1 / c)) ≤ M' := by
      have hpow : w r / (R₀ + r) ^ (3 / 2 : ℝ) = (R₀ + r) ^ (-(1 / 4 : ℝ)) := by
        dsimp [w]; rw [← Real.rpow_sub hpos_r]; norm_num
      have hle1 : (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
        calc (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one hge1 (by norm_num)
          _ = 1 := Real.one_rpow _
      have heq : w r * (M' * (1 / c)) = (M' / 2) * (w r / (R₀ + r) ^ (3 / 2 : ℝ)) := by
        dsimp [c]; ring
      rw [heq, hpow]
      have hhalf : (M' / 2) * (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ M' / 2 := by
        calc (M' / 2) * (R₀ + r) ^ (-(1 / 4 : ℝ)) ≤ (M' / 2) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (by linarith)
          _ = M' / 2 := mul_one _
      linarith
    dsimp [C₁']
    linarith [mul_add (w r)
      (4 * C_φ' * M₀ * (R₀ + r) ^ (-(1 / 2 : ℝ)) * (1 / c ^ 2)) (M' * (1 / c))]
  have hC₂'_bd : ∫ s in Ioi (0 : ℝ), ‖hK'₂ s‖ ≤ C₂' := by
    have hpt : ∀ s ∈ Ioi (0 : ℝ), ‖hK'₂ s‖ ≤ M' * (R₀ + s) ^ (-(5 / 4 : ℝ)) := fun s hs ↦ by
      have hpos_s : 0 < R₀ + s := by linarith [hs.out]
      dsimp [hK'₂, w]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos_s.le _),
        ← Real.rpow_neg hpos_s.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hq'_bd s hs.out.le).2 (Real.rpow_nonneg hpos_s.le _)
    calc ∫ s in Ioi (0 : ℝ), ‖hK'₂ s‖
      _ ≤ ∫ s in Ioi (0 : ℝ), M' * (R₀ + s) ^ (-(5 / 4 : ℝ)) :=
          setIntegral_mono_on hhK'₂_int.norm (hpow54.1.const_mul M') measurableSet_Ioi hpt
      _ = M' * ∫ s in Ioi (0 : ℝ), (R₀ + s) ^ (-(5 / 4 : ℝ)) := integral_const_mul _ _
      _ = C₂' := by rw [hpow54.2]
  let K' : RaySpace →L[ℂ] RaySpace :=
    mkRayOp2 a₁ a₂ f₁ f₂ hK'₂ ha₁_c ha₂_c hf₁_c hf₂_c hhK'₂_c hf₁_int hf₂_int hhK'₂_int
      C₁' C₂' hC₁'_nn hC₂'_nn hC₁'_bd hC₂'_bd
  -- Prove HasDerivAt K K' x₀ in operator norm
  have hK_deriv : HasDerivAt K K' x₀ :=
    hasDerivAt_stokesRay_op_aux k hy_d1 hy_d2 hy_d3 hR₀_x₀ hR₀_ev hK_eval
      (mkRayOp2_apply_fst_split (ha₁ := ha₁_c) (ha₂ := ha₂_c) (hf₁c := hf₁_c)
        (hf₂c := hf₂_c) (hhc := hhK'₂_c) (hf₁ := hf₁_int) (hf₂ := hf₂_int) (hh := hhK'₂_int)
        (hC₁_nn := hC₁'_nn) (hC₂_nn := hC₂'_nn) (hC₁ := hC₁'_bd) (hC₂ := hC₂'_bd))
      (mkRayOp2_apply_snd (ha₁ := ha₁_c) (ha₂ := ha₂_c) (hf₁c := hf₁_c)
        (hf₂c := hf₂_c) (hhc := hhK'₂_c) (hf₁ := hf₁_int) (hf₂ := hf₂_int) (hh := hhK'₂_int)
        (hC₁_nn := hC₁'_nn) (hC₂_nn := hC₂'_nn) (hC₁ := hC₁'_bd) (hC₂ := hC₂'_bd))
      hγ_cont hw_cont hu_cont hf₁_c hf₂_c hhK'₂_c hf₁_int hf₂_int hhK'₂_int hφ'_diff
  -- Tail-vanishing of second components of K x₀ and K'
  have hK0_tail : ∀ g : RaySpace, Tendsto (fun r : ℝ ↦ (K x₀ g (clampNonneg r)).2) atTop (𝓝 0) := by
    intro g
    have hg1_c : Continuous (fun s : ℝ ↦ (g (clampNonneg s)).1) :=
      continuous_fst.comp (g.continuous.comp continuous_clampNonneg)
    have hint : IntegrableOn (fun s ↦ (w s : ℂ)⁻¹ * q₂ x₀ s * (g (clampNonneg s)).1) (Ioi 0) := by
      refine (hpow54.1.const_mul (M₀ * ‖g‖)).mono'
        ((((hw_cont.inv₀ fun s hs ↦ by
              exact_mod_cast (Real.rpow_pos_of_pos (by linarith [hs.out]) _).ne').mul hq₂₀_cont).mul
          hg1_c.continuousOn).mono Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hs.out]) _),
        ← Real.rpow_neg (by linarith [hs.out])]
      calc (R₀ + s) ^ (-(5 / 4 : ℝ)) * ‖q₂ x₀ s‖ * ‖(g (clampNonneg s)).1‖
        _ ≤ (R₀ + s) ^ (-(5 / 4 : ℝ)) * M₀ * ‖g‖ :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (hq₀_bd s hs.out.le).2
                (Real.rpow_nonneg (by linarith [hs.out]) _))
              (le_trans (norm_fst_le _) (g.norm_coe_le_norm _))
              (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (by linarith [hs.out]) _) hM₀_pos.le)
        _ = _ := by ring
    have hlim := (tendsto_integral_Ioi_atTop_zero hint).neg
    rw [neg_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [(hK_eval x₀ hR₀_x₀ g (clampNonneg r)).2, clampNonneg_coe_of_nonneg hr]
  have hK'_tail : ∀ g : RaySpace, Tendsto (fun r : ℝ ↦ (K' g (clampNonneg r)).2) atTop (𝓝 0) := by
    intro g
    have hg1_c : Continuous (fun s : ℝ ↦ (g (clampNonneg s)).1) :=
      continuous_fst.comp (g.continuous.comp continuous_clampNonneg)
    have hint : IntegrableOn (fun s ↦ hK'₂ s * (g (clampNonneg s)).1) (Ioi 0) := by
      exact (hhK'₂_int.norm.const_mul ‖g‖).mono'
        (((hhK'₂_c.mul hg1_c.continuousOn).mono Ioi_subset_Ici_self).aestronglyMeasurable
          measurableSet_Ioi)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
            rw [norm_mul, mul_comm ‖g‖]
            exact mul_le_mul_of_nonneg_left
              (le_trans (norm_fst_le _) (g.norm_coe_le_norm _)) (norm_nonneg _))
    have hlim := (tendsto_integral_Ioi_atTop_zero hint).neg
    rw [neg_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [mkRayOp2_apply_snd (ha₁ := ha₁_c) (ha₂ := ha₂_c) (hf₁c := hf₁_c) (hf₂c := hf₂_c)
      (hhc := hhK'₂_c) (hf₁ := hf₁_int) (hf₂ := hf₂_int) (hh := hhK'₂_int)
      (hC₁_nn := hC₁'_nn) (hC₂_nn := hC₂'_nn) (hC₁ := hC₁'_bd) (hC₂ := hC₂'_bd),
      clampNonneg_coe_of_nonneg hr]
  -- Assemble all conclusions
  refine ⟨K, K', hR₀_ev.mono fun x hRx ↦ hK_norm x hRx, hK_x₀, hK_deriv, hK0_tail, hK'_tail,
    ?_, ?_⟩
  · refine hR₀_ev.mono fun x hRx hKx ↦ ?_
    have hspec := (hexists x hRx).choose_spec
    have hK_eq : K x = (hexists x hRx).choose := by
      dsimp [K]; simp only [hRx, ↓reduceDIte]
    have hg_eq : linResolvent (K x) hKx rayConstOne =
        linResolvent (hexists x hRx).choose hspec.1 rayConstOne := by
      have heq1 : linResolvent (K x) hKx rayConstOne =
          rayConstOne + (hexists x hRx).choose (linResolvent (K x) hKx rayConstOne) := by
        rw [← hK_eq]; exact linResolvent_eq (K x) hKx rayConstOne
      exact linResolvent_unique (hexists x hRx).choose hspec.1 rayConstOne _ heq1
    intro g m r hr
    have hsol := stokesSolution_eq_ray_fixedPoint k x (y x) (deriv y x) hRx
      (hexists x hRx).choose hspec.1 hspec.2.2.1 hspec.2.2.2.1 r hr
    simpa only [g, m, hg_eq] using hsol
  · intro hK₀
    have hspec := (hexists x₀ hR₀_x₀).choose_spec
    have hK_eq : K x₀ = (hexists x₀ hR₀_x₀).choose := by
      dsimp [K]; simp only [show stokesRadius x₀ (y x₀) (deriv y x₀) ≤ R₀ from hR₀_x₀, ↓reduceDIte]
    have hg_eq : linResolvent (K x₀) hK₀ rayConstOne =
        linResolvent (hexists x₀ hR₀_x₀).choose hspec.1 rayConstOne := by
      have heq1 : linResolvent (K x₀) hK₀ rayConstOne =
          rayConstOne + (hexists x₀ hR₀_x₀).choose (linResolvent (K x₀) hK₀ rayConstOne) := by
        rw [← hK_eq]; exact linResolvent_eq (K x₀) hK₀ rayConstOne
      exact linResolvent_unique (hexists x₀ hR₀_x₀).choose hspec.1 rayConstOne _ heq1
    exact ⟨by simpa only [hg_eq] using hspec.2.2.2.1,
      fun r hr ↦ by simpa only [hg_eq] using (hspec.2.2.2.2 r hr).1⟩

end OperatorDeriv

/-! ### 2. Jimbo–Miwa–Ueno Deformation Equation and Isomonodromic Invariance -/

section Isomonodromy

/-- **Jimbo–Miwa–Ueno deformation equation at $\lambda = 0$**: for any holomorphic solution $y(x)$
of the complex Painlevé I equation on an open set $U \subseteq \mathbb{C}$, any $x_0 \in U$, and
any sector index $k \in \mathbb{Z}$, the canonical Stokes solution $\Psi_k(0; x)$ satisfies
$$\partial_x \Psi_k(0; x)\big|_{x = x_0} = B(0; y(x_0))\,\Psi_k(0; x_0).$$ -/
theorem hasDerivAt_stokesSolution_zero {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (k : ℤ) :
    HasDerivAt (fun x ↦ stokesSolution k x (y x) (deriv y x) 0)
      (laxB (y x₀) 0 (stokesSolution k x₀ (y x₀) (deriv y x₀) 0)) x₀ := by
  let y₀ : ℂ := y x₀
  let yp₀ : ℂ := deriv y x₀
  let ypp₀ : ℂ := 6 * y₀ ^ 2 - x₀
  have hy_d1 : HasDerivAt y yp₀ x₀ :=
    (hy.differentiableOn.differentiableAt (hU.mem_nhds hx₀)).hasDerivAt
  have hy_d3 : HasDerivAt (fun x ↦ 6 * (y x) ^ 2 - x) (12 * y₀ * yp₀ - 1) x₀ := by
    refine (((hy_d1.pow 2).const_mul (6 : ℂ)).sub (hasDerivAt_id x₀)).congr_deriv ?_
    dsimp [y₀, yp₀]; ring
  let R₀ : ℝ := stokesRadius x₀ y₀ yp₀ + 1
  have hR₀_ge16 : 16 ≤ R₀ := by linarith [stokesRadius_ge_16 x₀ y₀ yp₀]
  have hR₀_x₀ : stokesRadius x₀ y₀ yp₀ ≤ R₀ := by dsimp [R₀]; linarith
  let w : ℝ → ℝ := fun r ↦ (R₀ + r) ^ (5 / 4 : ℝ)
  let γ : ℝ → ℂ := fun r ↦ ((R₀ + r : ℝ) : ℂ) * stokesDir k
  obtain ⟨K, K', hK_ev, hK_x₀, hK_d, hK0_tail, hK'_tail, hsol_ev, hlast⟩ :=
    exists_stokesRay_op_hasDerivAt hU hy hx₀ k
  obtain ⟨hm₀_lim, hm₀_1_bd⟩ := hlast hK_x₀
  let g : ℂ → RaySpace := fun x ↦
    if hKx : ‖K x‖ ≤ 1 / 2 then linResolvent (K x) hKx rayConstOne else 0
  have hg_ev : ∀ᶠ x in 𝓝 x₀, g x = rayConstOne + K x (g x) := by
    refine hK_ev.mono fun x hKx ↦ ?_
    dsimp [g]; simp only [hKx, ↓reduceDIte]; exact linResolvent_eq (K x) hKx rayConstOne
  let g' : RaySpace := linResolvent (K x₀) hK_x₀ (0 + K' (g x₀))
  have hg_d : HasDerivAt g g' x₀ :=
    hasDerivAt_linResolvent hK_ev hK_x₀ hK_d (hasDerivAt_const x₀ rayConstOne) g hg_ev
  -- Pointwise x-derivative of ψ(γ r, x) for every r ≥ 1
  let ψ : ℂ → ℂ → ℂ × ℂ := fun ζ x ↦ stokesSolution k x (y x) (deriv y x) ζ
  let m₀ : ℝ → ℂ × ℂ := fun r ↦
    ((w r : ℂ)⁻¹ * (g x₀ (clampNonneg r)).1, (g x₀ (clampNonneg r)).2)
  let m' : ℝ → ℂ × ℂ := fun r ↦
    ((w r : ℂ)⁻¹ * (g' (clampNonneg r)).1, (g' (clampNonneg r)).2)
  let u₀ : ℝ → ℂ := fun r ↦ stokesU k y₀ (γ r)
  let φ₀ : ℝ → ℂ := fun r ↦ laxPhase y₀ ypp₀ (u₀ r) (γ r)
  let defVec : ℝ → ℂ × ℂ := fun r ↦
    ((2 * u₀ r ^ 2 - yp₀ * ypp₀ / u₀ r ^ 2) * (m₀ r).1 + yp₀ / (2 * u₀ r ^ 4) * (m₀ r).2 + (m' r).1,
     yp₀ / (2 * u₀ r ^ 4) * (m₀ r).1 - yp₀ * ypp₀ / u₀ r ^ 2 * (m₀ r).2 + (m' r).2)
  have hψ_ray_d : ∀ r ≥ (1 : ℝ),
      HasDerivAt (fun x ↦ ψ (γ r) x)
        (laxB y₀ (γ r) (ψ (γ r) x₀) +
          Complex.exp (-φ₀ r) • laxGaugeT (u₀ r) (defVec r)) x₀ := by
    intro r hr
    have hr0 : 0 ≤ r := by linarith
    have g0 := stokesRay_geom_bounds k hR₀_x₀ hr0
    have hu_ne : u₀ r ≠ 0 := stokesU_ne_zero k g0.2.2.1
    have hu4 : u₀ r ^ 4 = γ r + 2 * y₀ := stokesU_pow_four k g0.2.2.1
    have hu_d : HasDerivAt (fun x ↦ stokesU k (y x) (γ r))
        (2 * yp₀ * u₀ r / (4 * (γ r + 2 * y₀))) x₀ := by
      have heq_u : (fun x ↦ stokesU k (y x) (γ r)) =
          fun x ↦ stokesUPref k * ((stokesDir k)⁻¹ * (γ r + 2 * y x)) ^ (1 / 4 : ℂ) := by
        funext x; exact stokesU_def k (y x) (γ r)
      rw [heq_u]
      have harg : HasDerivAt (fun x ↦ (stokesDir k)⁻¹ * (γ r + 2 * y x))
          ((stokesDir k)⁻¹ * (2 * yp₀)) x₀ := by
        simpa using ((hy_d1.const_mul (2 : ℂ)).const_add (γ r)).const_mul (stokesDir k)⁻¹
      have hcp := (harg.cpow_const (c := (1 / 4 : ℂ)) g0.2.1).const_mul (stokesUPref k)
      refine hcp.congr_deriv ?_
      set z : ℂ := (stokesDir k)⁻¹ * (γ r + 2 * y₀)
      have hz_ne : z ≠ 0 := mul_ne_zero (inv_ne_zero (stokesDir_ne_zero k)) g0.2.2.1
      have hsub : (1 / 4 : ℂ) - 1 = (1 / 4 : ℂ) + (-1 : ℂ) := by ring
      rw [hsub, Complex.cpow_add _ _ hz_ne, Complex.cpow_neg_one]
      have hd_ne : stokesDir k ≠ 0 := stokesDir_ne_zero k
      have hu_eq : stokesUPref k * z ^ (1 / 4 : ℂ) = u₀ r := (stokesU_def k y₀ (γ r)).symm
      calc stokesUPref k * ((1 / 4 : ℂ) * (z ^ (1 / 4 : ℂ) * z⁻¹) * ((stokesDir k)⁻¹ * (2 * yp₀)))
        _ = (1 / 4 : ℂ) * (stokesUPref k * z ^ (1 / 4 : ℂ)) *
              (z⁻¹ * (stokesDir k)⁻¹) * (2 * yp₀) := by ring
        _ = (1 / 4 : ℂ) * u₀ r * (γ r + 2 * y₀)⁻¹ * (2 * yp₀) := by
            rw [hu_eq]; congr 2; dsimp [z]; rw [mul_inv, inv_inv]; field_simp [hd_ne, g0.2.2.1]
        _ = 2 * yp₀ * u₀ r / (4 * (γ r + 2 * y₀)) := by
            field_simp [g0.2.2.1]
    have hm_d : HasDerivAt
        (fun x ↦ ((w r : ℂ)⁻¹ * (g x (clampNonneg r)).1, (g x (clampNonneg r)).2)) (m' r) x₀ := by
      let ev₁ : RaySpace →L[ℂ] ℂ :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (BoundedContinuousFunction.evalCLM ℂ (clampNonneg r))
      let ev₂ : RaySpace →L[ℂ] ℂ :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (BoundedContinuousFunction.evalCLM ℂ (clampNonneg r))
      have h1 : HasDerivAt (fun x ↦ (w r : ℂ)⁻¹ * (g x (clampNonneg r)).1)
          ((w r : ℂ)⁻¹ * (g' (clampNonneg r)).1) x₀ :=
        (ev₁.hasFDerivAt.comp_hasDerivAt x₀ hg_d).const_mul _
      have h2 : HasDerivAt (fun x ↦ (g x (clampNonneg r)).2) (g' (clampNonneg r)).2 x₀ :=
        ev₂.hasFDerivAt.comp_hasDerivAt x₀ hg_d
      exact h1.prodMk h2
    have hgd := hasDerivAt_x_gauge_defect hy_d1 hy_d3 hu_ne hu4 hu_d
      (Eventually.of_forall fun _ ↦ rfl) hm_d
    have hψ_ev : (fun x ↦ ψ (γ r) x) =ᶠ[𝓝 x₀]
        (fun x ↦ Complex.exp (-laxPhase (y x) (6 * (y x) ^ 2 - x) (stokesU k (y x) (γ r)) (γ r)) •
          laxGaugeT (stokesU k (y x) (γ r))
            ((w r : ℂ)⁻¹ * (g x (clampNonneg r)).1, (g x (clampNonneg r)).2)) := by
      filter_upwards [hK_ev, hsol_ev] with x hKx hsol
      dsimp [ψ, g]; simp only [hKx, ↓reduceDIte]; exact hsol hKx r hr
    have hψ_eq0 : ψ (γ r) x₀ = Complex.exp (-φ₀ r) • laxGaugeT (u₀ r) (m₀ r) := hψ_ev.self_of_nhds
    have hgd' := hgd.congr_of_eventuallyEq hψ_ev
    simpa only [← hψ_eq0, y₀, yp₀, ypp₀, u₀, φ₀, m₀, defVec] using hgd'
  -- Express the x-derivative defect along the entire λ-plane via hasDerivAt_x_lax_defect
  let v₁ : ℂ × ℂ := laxB y₀ (γ 1) (ψ (γ 1) x₀) +
    Complex.exp (-φ₀ 1) • laxGaugeT (u₀ 1) (defVec 1)
  let D : ℂ → ℂ × ℂ := laxFlow x₀ y₀ yp₀ (γ 1) (v₁ - laxB y₀ (γ 1) (ψ (γ 1) x₀))
  have hψ_ode : ∀ᶠ x in 𝓝 x₀, ∀ ζ : ℂ,
      HasDerivAt (fun w ↦ ψ w x) (laxA x (y x) (deriv y x) ζ (ψ ζ x)) ζ :=
    Eventually.of_forall fun x ζ ↦ hasDerivAt_stokesSolution k x (y x) (deriv y x) ζ
  have hdef_all : ∀ ζ₁ : ℂ, HasDerivAt (fun x ↦ ψ ζ₁ x) (laxB y₀ ζ₁ (ψ ζ₁ x₀) + D ζ₁) x₀ :=
    fun ζ₁ ↦ hasDerivAt_x_lax_defect hU hy hx₀ (γ 1) ζ₁ v₁ ψ hψ_ode (hψ_ray_d 1 le_rfl)
  have hD_ray : ∀ r ≥ (1 : ℝ), D (γ r) = Complex.exp (-φ₀ r) • laxGaugeT (u₀ r) (defVec r) := by
    intro r hr
    have huniq := (hdef_all (γ r)).unique (hψ_ray_d r hr)
    exact add_left_cancel huniq
  -- Show defVec r → (0, 0) as r → ∞
  have hg'_tail : Tendsto (fun r : ℝ ↦ (g' (clampNonneg r)).2) atTop (𝓝 0) := by
    have heq : g' = K' (g x₀) + K x₀ g' := by
      have h := linResolvent_eq (K x₀) hK_x₀ (0 + K' (g x₀))
      simpa [g'] using h
    have hlim : Tendsto (fun r : ℝ ↦ (K' (g x₀) (clampNonneg r)).2 +
        (K x₀ g' (clampNonneg r)).2) atTop (𝓝 (0 + 0)) :=
      (hK'_tail (g x₀)).add (hK0_tail g')
    rw [add_zero] at hlim
    refine hlim.congr fun r ↦ ?_
    nth_rw 2 [heq]; rfl
  have hm₀_tendsto : Tendsto m₀ atTop (𝓝 (0, 1)) := by
    have hgx₀ : g x₀ = linResolvent (K x₀) hK_x₀ rayConstOne := by
      dsimp [g]; simp only [hK_x₀, ↓reduceDIte]
    simpa only [m₀, hgx₀] using hm₀_lim
  have hinv_u2_tendsto : Tendsto (fun r : ℝ ↦ (u₀ r ^ 2)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrad : Tendsto (fun r : ℝ ↦ 2 * (R₀ + r) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 := (h1.comp (tendsto_atTop_add_const_left atTop R₀ tendsto_id)).const_mul 2
      simpa using h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrad
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have g0 := stokesRay_geom_bounds k hR₀_x₀ hr
    have hpos_r : 0 < R₀ + r := by linarith
    rw [norm_inv, Real.rpow_neg hpos_r.le]
    calc ‖u₀ r ^ 2‖⁻¹ ≤ ((1 / 2 : ℝ) * (R₀ + r) ^ (1 / 2 : ℝ))⁻¹ :=
          inv_anti₀ (by positivity) g0.2.2.2.1
      _ = 2 * ((R₀ + r) ^ (1 / 2 : ℝ))⁻¹ := by ring
  have hinv_u4_tendsto : Tendsto (fun r : ℝ ↦ (u₀ r ^ 4)⁻¹) atTop (𝓝 0) := by
    have h := hinv_u2_tendsto.mul hinv_u2_tendsto
    rw [mul_zero] at h
    refine h.congr fun r ↦ ?_; rw [show u₀ r ^ 4 = u₀ r ^ 2 * u₀ r ^ 2 by ring, mul_inv]
  have hu2_m1_tendsto : Tendsto (fun r : ℝ ↦ u₀ r ^ 2 * (m₀ r).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrad : Tendsto (fun r : ℝ ↦ 4 * (R₀ + r) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 := (h1.comp (tendsto_atTop_add_const_left atTop R₀ tendsto_id)).const_mul 4
      simpa using h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrad
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have g0 := stokesRay_geom_bounds k hR₀_x₀ hr
    have hpos_r : 0 < R₀ + r := by linarith
    have hgx₀ : g x₀ = linResolvent (K x₀) hK_x₀ rayConstOne := by
      dsimp [g]; simp only [hK_x₀, ↓reduceDIte]
    have hm1 : ‖(m₀ r).1‖ ≤ 2 * (R₀ + r) ^ (-(5 / 4 : ℝ)) := by
      simpa only [m₀, hgx₀] using hm₀_1_bd r hr
    rw [norm_mul]
    calc ‖u₀ r ^ 2‖ * ‖(m₀ r).1‖
      _ ≤ (2 * (R₀ + r) ^ (1 / 2 : ℝ)) * (2 * (R₀ + r) ^ (-(5 / 4 : ℝ))) :=
          mul_le_mul g0.2.2.2.2 hm1 (norm_nonneg _) (by positivity)
      _ = 4 * ((R₀ + r) ^ (1 / 2 : ℝ) * (R₀ + r) ^ (-(5 / 4 : ℝ))) := by ring
      _ = 4 * (R₀ + r) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add hpos_r]; norm_num
  have hm'1_tendsto : Tendsto (fun r : ℝ ↦ (m' r).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrad : Tendsto (fun r : ℝ ↦ ‖g'‖ * (R₀ + r) ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have h2 := (h1.comp (tendsto_atTop_add_const_left atTop R₀ tendsto_id)).const_mul ‖g'‖
      simpa using h2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrad
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hpos_r : 0 < R₀ + r := by linarith
    dsimp [m', w]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos_r.le _),
      ← Real.rpow_neg hpos_r.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_trans (norm_fst_le _) (g'.norm_coe_le_norm _))
      (by positivity)
  have hm₀1_t : Tendsto (fun r : ℝ ↦ (m₀ r).1) atTop (𝓝 0) :=
    continuous_fst.continuousAt.tendsto.comp hm₀_tendsto
  have hm₀2_t : Tendsto (fun r : ℝ ↦ (m₀ r).2) atTop (𝓝 1) :=
    continuous_snd.continuousAt.tendsto.comp hm₀_tendsto
  have hdef_tendsto : Tendsto defVec atTop (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun r : ℝ ↦ (defVec r).1) atTop (𝓝 0) := by
      have ha : Tendsto (fun r : ℝ ↦ 2 * (u₀ r ^ 2 * (m₀ r).1)) atTop (𝓝 0) := by
        simpa using hu2_m1_tendsto.const_mul (2 : ℂ)
      have hb : Tendsto (fun r : ℝ ↦ yp₀ * ypp₀ * (u₀ r ^ 2)⁻¹ * (m₀ r).1) atTop (𝓝 0) := by
        simpa using ((hinv_u2_tendsto.const_mul (yp₀ * ypp₀)).mul hm₀1_t)
      have hc : Tendsto (fun r : ℝ ↦ (yp₀ / 2) * (u₀ r ^ 4)⁻¹ * (m₀ r).2) atTop (𝓝 0) := by
        simpa using ((hinv_u4_tendsto.const_mul (yp₀ / 2)).mul hm₀2_t)
      have htot := ((ha.sub hb).add hc).add hm'1_tendsto
      simp only [sub_zero, add_zero] at htot
      refine htot.congr fun r ↦ ?_; dsimp [defVec]; ring
    have h2 : Tendsto (fun r : ℝ ↦ (defVec r).2) atTop (𝓝 0) := by
      have ha : Tendsto (fun r : ℝ ↦ (yp₀ / 2) * (u₀ r ^ 4)⁻¹ * (m₀ r).1) atTop (𝓝 0) := by
        simpa using ((hinv_u4_tendsto.const_mul (yp₀ / 2)).mul hm₀1_t)
      have hb : Tendsto (fun r : ℝ ↦ yp₀ * ypp₀ * (u₀ r ^ 2)⁻¹ * (m₀ r).2) atTop (𝓝 0) := by
        simpa using ((hinv_u2_tendsto.const_mul (yp₀ * ypp₀)).mul hm₀2_t)
      have htot := (ha.sub hb).add hg'_tail
      simp only [sub_zero, add_zero] at htot
      refine htot.congr fun r ↦ ?_; dsimp [defVec, m']; ring
    exact h1.prodMk_nhds h2
  -- Show D = 0 using the Stokes basis {ψ_k, ψ_{k+1}} and laxDet_stokesSolution_succ
  let ψk : ℂ → ℂ × ℂ := stokesSolution k x₀ y₀ yp₀
  let ψk1 : ℂ → ℂ × ℂ := stokesSolution (k + 1) x₀ y₀ yp₀
  have hD_ode : ∀ ζ : ℂ, HasDerivAt D (laxA x₀ y₀ yp₀ ζ (D ζ)) ζ := hasDerivAt_laxFlow _ _ _ _ _
  have hψk_ode : ∀ ζ : ℂ, HasDerivAt ψk (laxA x₀ y₀ yp₀ ζ (ψk ζ)) ζ :=
    hasDerivAt_stokesSolution k x₀ y₀ yp₀
  have hψk1_ode : ∀ ζ : ℂ, HasDerivAt ψk1 (laxA x₀ y₀ yp₀ ζ (ψk1 ζ)) ζ :=
    hasDerivAt_stokesSolution (k + 1) x₀ y₀ yp₀
  have hcβ_const : ∀ ζ : ℂ, laxDet (ψk ζ) (D ζ) = laxDet (ψk 0) (D 0) := fun ζ ↦
    laxDet_const_of_lax_ode hψk_ode hD_ode ζ 0
  have hcα_const : ∀ ζ : ℂ, laxDet (D ζ) (ψk1 ζ) = laxDet (D 0) (ψk1 0) := fun ζ ↦
    laxDet_const_of_lax_ode hD_ode hψk1_ode ζ 0
  -- First, laxDet (ψk 0) (D 0) = 0 since along ray k the determinant decays exponentially
  have hcβ_zero : laxDet (ψk 0) (D 0) = 0 := by
    have hexp_t : Tendsto (fun r : ℝ ↦ Complex.exp (-2 * φ₀ r)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrad : Tendsto (fun r : ℝ ↦ Real.exp (-2 * (φ₀ 0).re) *
          Real.exp (-(2 * R₀ ^ (3 / 2 : ℝ)) * r)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ ↦ -(2 * R₀ ^ (3 / 2 : ℝ)) * r) atTop atBot := by
          have hc : 0 < 2 * R₀ ^ (3 / 2 : ℝ) := by positivity
          exact (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)).congr fun r ↦ by
            simp [neg_mul]
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp (-2 * (φ₀ 0).re))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrad
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [Complex.norm_exp, show (-2 * φ₀ r).re = -2 * (φ₀ r).re by simp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre := stokes_ray_phase_re_sub_le (x := x₀) (y := y₀) (yp := yp₀) (R₀ := R₀)
        k hR₀_x₀ (r := 0) (s := r) le_rfl hr
      simp only [add_zero, sub_zero] at hre
      dsimp [φ₀, u₀, γ] at hre ⊢; simp only [add_zero] at hre ⊢; linarith
    have hdet_t : Tendsto (fun r : ℝ ↦ -Complex.exp (-2 * φ₀ r) * laxDet (m₀ r) (defVec r))
        atTop (𝓝 0) := by
      have hld : Tendsto (fun r : ℝ ↦ laxDet (m₀ r) (defVec r)) atTop
          (𝓝 (laxDet (0, 1) (0, 0))) := by
        have h1 := hm₀1_t.mul (continuous_snd.continuousAt.tendsto.comp hdef_tendsto)
        have h2 := hm₀2_t.mul (continuous_fst.continuousAt.tendsto.comp hdef_tendsto)
        simpa [laxDet_def] using h1.sub h2
      simpa [laxDet_def] using hexp_t.neg.mul hld
    have hdet_eq : ∀ᶠ r in atTop,
        -Complex.exp (-2 * φ₀ r) * laxDet (m₀ r) (defVec r) = laxDet (ψk 0) (D 0) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      rw [← hcβ_const (γ r)]
      have hψk_r : ψk (γ r) = Complex.exp (-φ₀ r) • laxGaugeT (u₀ r) (m₀ r) := by
        have h1 := hsol_ev.self_of_nhds hK_x₀ r hr
        have hgx₀ : g x₀ = linResolvent (K x₀) hK_x₀ rayConstOne := by
          dsimp [g]; simp only [hK_x₀, ↓reduceDIte]
        simpa only [ψk, φ₀, u₀, m₀, hgx₀] using h1
      rw [hψk_r, hD_ray r hr, laxDet_smul_left, laxDet_smul_right,
        laxDet_laxGaugeT (stokesU_ne_zero k (stokesRay_geom_bounds k hR₀_x₀ (by linarith)).2.2.1)]
      have hexp2 : Complex.exp (-φ₀ r) * Complex.exp (-φ₀ r) = Complex.exp (-2 * φ₀ r) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (laxDet (m₀ r) (defVec r)) * hexp2
    exact (tendsto_nhds_unique (hdet_t.congr' hdet_eq) tendsto_const_nhds).symm
  -- Second, express D as a scalar multiple of ψk and take r → ∞ to get D 0 = 0
  have hD_zero : D 0 = 0 := by
    have hW : ∀ ζ : ℂ, laxDet (ψk ζ) (ψk1 ζ) = Complex.I := fun ζ ↦ by
      have hd : ∀ z : ℂ, HasDerivAt (fun w ↦ laxDet (ψk w) (ψk1 w)) 0 z := fun z ↦
        hasDerivAt_laxDet_laxA (γ := id) (γ' := 1) (by simpa using hψk_ode z)
          (by simpa using hψk1_ode z)
      have hconst : laxDet (ψk ζ) (ψk1 ζ) = laxDet (ψk 0) (ψk1 0) :=
        is_const_of_deriv_eq_zero (fun z ↦ (hd z).differentiableAt) (fun z ↦ (hd z).deriv) ζ 0
      exact hconst.trans (laxDet_stokesSolution_succ k x₀ y₀ yp₀)
    let α : ℂ := laxDet (D 0) (ψk1 0) / Complex.I
    have hD_eq : ∀ ζ : ℂ, D ζ = α • ψk ζ := fun ζ ↦ by
      have hexp := laxDet_basis_expand (u := ψk ζ) (v := ψk1 ζ)
        (by rw [hW ζ]; exact Complex.I_ne_zero) (D ζ)
      rw [hcα_const ζ, hcβ_const ζ, hcβ_zero, zero_div, zero_smul, add_zero, hW ζ] at hexp
      exact hexp
    have hα_zero : α = 0 := by
      have hdef_eq : ∀ᶠ r in atTop, defVec r = α • m₀ r := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
        have h1 := hD_eq (γ r)
        have hψk_r : ψk (γ r) = Complex.exp (-φ₀ r) • laxGaugeT (u₀ r) (m₀ r) := by
          have h := hsol_ev.self_of_nhds hK_x₀ r hr
          have hgx₀ : g x₀ = linResolvent (K x₀) hK_x₀ rayConstOne := by
            dsimp [g]; simp only [hK_x₀, ↓reduceDIte]
          simpa only [ψk, φ₀, u₀, m₀, hgx₀] using h
        rw [hD_ray r hr, hψk_r, ← smul_assoc, smul_eq_mul, mul_comm α, ← smul_eq_mul,
          smul_assoc, ← laxGaugeT_smul] at h1
        have h2 := congr_arg (fun v ↦ Complex.exp (φ₀ r) • laxGaugeTInv (u₀ r) v) h1
        have hune : u₀ r ≠ 0 :=
          stokesU_ne_zero k (stokesRay_geom_bounds k hR₀_x₀ (by linarith)).2.2.1
        have hinv_smul : ∀ (c : ℂ) (v : ℂ × ℂ),
            laxGaugeTInv (u₀ r) (c • v) = c • laxGaugeTInv (u₀ r) v := fun c v ↦ by
          ext <;> (simp only [laxGaugeTInv_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
        rw [hinv_smul, hinv_smul, laxGaugeT_inv_left hune, laxGaugeT_inv_left hune,
          ← smul_assoc, ← smul_assoc, smul_eq_mul, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, one_smul, one_smul] at h2
        exact h2
      have hα_t : Tendsto (fun r : ℝ ↦ α • m₀ r) atTop (𝓝 (α • ((0 : ℂ), (1 : ℂ)))) :=
        tendsto_const_nhds.smul hm₀_tendsto
      have heq0 := tendsto_nhds_unique (hdef_tendsto.congr' hdef_eq) hα_t
      have hsnd := congr_arg Prod.snd heq0
      simpa using hsnd.symm
    rw [hD_eq 0, hα_zero, zero_smul]
  have hfinal := hdef_all 0
  rwa [hD_zero, add_zero] at hfinal

/-- **Zero derivative of every Stokes multiplier**: along any holomorphic solution $y(x)$ of
Painlevé I on an open set $U \subseteq \mathbb{C}$, the $x$-derivative of $s_k(x, y(x), y'(x))$
vanishes identically on $U$. -/
theorem hasDerivAt_stokesMult_zero {y : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hy : IsComplexPainleveIOn y U) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (k : ℤ) :
    HasDerivAt (fun x ↦ stokesMult k x (y x) (deriv y x)) 0 x₀ := by
  have h1 := hasDerivAt_stokesSolution_zero hU hy hx₀ (k - 1)
  have h2 := hasDerivAt_stokesSolution_zero hU hy hx₀ (k + 1)
  have hdet := hasDerivAt_laxDet_laxB h1 h2
  have heq : (fun x ↦ stokesMult k x (y x) (deriv y x)) =
      fun x ↦ -Complex.I * laxDet (stokesSolution (k - 1) x (y x) (deriv y x) 0)
        (stokesSolution (k + 1) x (y x) (deriv y x) 0) := by
    funext x; exact stokesMult_def k x (y x) (deriv y x)
  rw [heq]
  simpa using hdet.const_mul (-Complex.I)

/-- **Isomonodromic constancy of Painlevé I Stokes multipliers**: on any connected open set
$U \subseteq \mathbb{C}$, for any holomorphic solution $y$ of $y'' = 6 y^2 - x$ on $U$, the
Stokes multipliers $s_k(x, y(x), y'(x))$ are independent of $x \in U$. -/
theorem stokesMult_const_of_isComplexPainleveIOn {y : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hy : IsComplexPainleveIOn y U)
    (k : ℤ) {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    stokesMult k x₁ (y x₁) (deriv y x₁) = stokesMult k x₂ (y x₂) (deriv y x₂) := by
  let F : ℂ → ℂ := fun x ↦ stokesMult k x (y x) (deriv y x)
  have hF_d : ∀ x ∈ U, HasDerivAt F 0 x := fun x hx ↦ hasDerivAt_stokesMult_zero hU hy hx k
  have hF_loc : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, F z = F x := by
    intro x hx
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hx
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr_pos) fun z hz ↦ ?_
    have hdiff : DifferentiableOn ℂ F (Metric.ball x r) := fun w hw ↦
      (hF_d w (hball hw)).differentiableAt.differentiableWithinAt
    have hfderiv : ∀ w ∈ Metric.ball x r, fderivWithin ℂ F (Metric.ball x r) w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hF_d w (hball hw)).hasFDerivAt.fderiv]
      ext; simp
    exact (Convex.is_const_of_fderivWithin_eq_zero (convex_ball x r) hdiff hfderiv hz
      (Metric.mem_ball_self hr_pos))
  let S : Set ℂ := {z ∈ U | F z = F x₁}
  let T : Set ℂ := {z ∈ U | F z ≠ F x₁}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    filter_upwards [hU.mem_nhds hz.1, hF_loc z hz.1] with w hwU hwF
    exact ⟨hwU, hwF.trans hz.2⟩
  have hT_open : IsOpen T := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
    filter_upwards [hU.mem_nhds hz.1, hF_loc z hz.1] with w hwU hwF
    exact ⟨hwU, fun h ↦ hz.2 (hwF.symm.trans h)⟩
  have hU_sub : U ⊆ S ∪ T := fun z hz ↦ (em (F z = F x₁)).imp (And.intro hz) (And.intro hz)
  exact (hUc.subset_left_of_subset_union hS_open hT_open
    (Set.disjoint_left.mpr fun _ hS hT ↦ hT.2 hS.2) hU_sub ⟨x₁, hx₁, hx₁, rfl⟩ hx₂).2.symm

end Isomonodromy

end

end PaperLib.Analysis.PainleveI
