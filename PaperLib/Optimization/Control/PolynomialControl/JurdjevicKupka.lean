module

public import PaperLib.Optimization.Control.PolynomialControl.Basic

import PaperLib.Optimization.Control.PolynomialControl.FastSteering
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# The Jurdjevic–Kupka Theorem for Odd-Degree Homogeneous Polynomial Control Systems

This module proves the Jurdjevic–Kupka odd-degree polynomial controllability theorem
`PaperLib.Dynamics.isStronglyControllable_of_odd_of_polyReachableSubmodule_eq_top` on
continuous-time control-affine trajectories over $\mathbb{R}^n$, derives its necessary and
sufficient algebraic and `Module.finrank` characterizations, and establishes explicit cubic base
cases together with the planar quadratic sharpness counterexample:

1. **Jurdjevic–Kupka odd-degree sufficiency theorem**:
   for odd degree $d$ and an input-symmetric order-$(d + 1)$ cubical tensor `𝒜`, full multilinear
   reachability `PaperLib.Dynamics.polyReachableSubmodule 𝒜 B = ⊤` implies
   `PaperLib.Dynamics.IsStronglyControllable (PaperLib.Dynamics.polyHomogDrift 𝒜) B`
   (V. Jurdjevic and I. Kupka, *Math. Ann.* **272** (1985), 361–368, Theorem 2), proved via
   `PaperLib.Dynamics.fastSteerableSubmodule`, multi-direction basis concatenation, Brouwer
   fixed-point shooting, and zero-equilibrium waiting.
2. **Necessary and sufficient algebraic rank criteria**:
   - `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_of_odd`: equivalence with
     `PaperLib.Dynamics.polyReachableSubmodule 𝒜 B = ⊤`.
   - `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_upTo_pred_of_odd`: equivalence
     with finite-horizon reachability
     `PaperLib.Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1) = ⊤`.
   - `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_finrank_of_odd`: equivalence with
     `Module.finrank ℝ (PaperLib.Dynamics.polyReachableSubmoduleUpTo 𝒜 B (n - 1)) = n`.
3. **Explicit base cases and odd-degree sharpness counterexample**:
   - `PaperLib.Dynamics.isStronglyControllable_scalarCubic`: strong controllability of the scalar
     cubic system $\dot{x}_0 = a x_0^3 + u_0$ on $\mathbb{R}^1$.
   - `PaperLib.Dynamics.isStronglyControllable_planarCubicChain`: strong controllability of the
     planar cubic integrator chain $\dot{x}_0 = u_0$, $\dot{x}_1 = x_0^3$ on $\mathbb{R}^2$ with
     `polyReachableSubmoduleUpTo = ⊤` at step $1$.
   - `PaperLib.Dynamics.not_isStronglyControllable_planarQuadChain` and
     `PaperLib.Dynamics.exists_even_inputSymmetric_polyReachableSubmodule_eq_top_not_controllable`:
     the planar quadratic system $\dot{x}_0 = u_0$, $\dot{x}_1 = x_0^2$ ($d = 2$) satisfies
     `IsInputSymmetricTensor` and `polyReachableSubmodule = ⊤`, yet every trajectory satisfies
     $x_1(t_0) \le x_1(t_1)$ ($t_0 \le t_1$) and fails strong controllability.

## Main declarations

- `PaperLib.Dynamics.isStronglyControllable_of_odd_of_polyReachableSubmodule_eq_top`
- `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_of_odd`
- `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_upTo_pred_of_odd`
- `PaperLib.Dynamics.isStronglyControllable_polyHomogDrift_iff_finrank_of_odd`
- `PaperLib.Dynamics.scalarCubicTensor`, `PaperLib.Dynamics.scalarUnitInput`,
  `PaperLib.Dynamics.isStronglyControllable_scalarCubic`
- `PaperLib.Dynamics.planarCubicChainTensor`, `PaperLib.Dynamics.planarFirstInput`,
  `PaperLib.Dynamics.isInputSymmetricTensor_planarCubicChainTensor`,
  `PaperLib.Dynamics.polyReachableSubmoduleUpTo_planarCubicChain_one`,
  `PaperLib.Dynamics.isStronglyControllable_planarCubicChain`
- `PaperLib.Dynamics.planarQuadChainTensor`,
  `PaperLib.Dynamics.isInputSymmetricTensor_planarQuadChainTensor`,
  `PaperLib.Dynamics.polyReachableSubmoduleUpTo_planarQuadChain_one`,
  `PaperLib.Dynamics.second_coord_mono_of_planarQuadChain`,
  `PaperLib.Dynamics.not_isStronglyControllable_planarQuadChain`,
  `PaperLib.Dynamics.exists_even_inputSymmetric_polyReachableSubmodule_eq_top_not_controllable`

## References

- V. Jurdjevic and I. Kupka, *Polynomial control systems*, Math. Ann. 272 (1985), 361–368,
  `doi:10.1007/bf01455564`.
- G. Stefani, U. Boscain, J.-P. Gauthier, A. Sarychev, and M. Sigalotti, *Geometric Control Theory
  and Sub-Riemannian Geometry*, Springer, 2014, `doi:10.1007/978-3-319-02132-4`.
- G. Conte, C. H. Moog, and A. M. Perdon, *Nonlinear Control Systems*, Springer, 1999,
  `doi:10.1007/bfb0109765`.
* Xin Mao, Anqi Dong, Ziqin He, Yidan Mei, Shenghan Mei, et al., *Tensor-based homogeneous
  polynomial dynamical system analysis from data*, arXiv:2503.17774 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped Matrix Topology

namespace PaperLib.Dynamics

/-! ### 1. Jurdjevic–Kupka odd-degree sufficiency theorem and algebraic rank criteria -/

section JurdjevicKupka

private lemma multi_fastSteerable_approx {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    ∀ (k : ℕ) {v : Fin k → Fin n → ℝ}, (∀ j, IsFastSteerable 𝒜 B (v j)) →
      ∀ (y₀ : Fin n → ℝ) {δ T_rem : ℝ}, 0 < δ → 0 < T_rem →
        ∃ T ∈ Set.Ioc 0 T_rem,
          ∃ (u : (Fin k → ℝ) × ℝ → Fin m → ℝ) (Φ : (Fin k → ℝ) → ℝ → Fin n → ℝ),
            Continuous u ∧
            (∀ ξ : Fin k → ℝ, u (ξ, 0) = 0 ∧ u (ξ, T) = 0) ∧
            ContinuousOn (fun ξ : Fin k → ℝ ↦ Φ ξ T) (Metric.closedBall 0 1) ∧
            ∀ ξ ∈ Metric.closedBall (0 : Fin k → ℝ) 1,
              Φ ξ 0 = y₀ ∧
              IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B (Φ ξ) (fun t ↦ u (ξ, t)) 0 T ∧
              ‖Φ ξ T - (y₀ + ∑ j : Fin k, ξ j • v j)‖ ≤ δ
  | 0, _, _, y₀, δ, T_rem, hδ, hT_rem => by
    obtain ⟨T, hT, u₀, φ₀, hu₀_c, hu₀_e, _, hφ₀_s⟩ :=
      isFastSteerable_iff.mp (isFastSteerable_zero 𝒜 B) (norm_nonneg y₀) hδ hT_rem
    have hy₀_mem : y₀ ∈ Metric.closedBall (0 : Fin n → ℝ) ‖y₀‖ := by
      simp [Metric.mem_closedBall]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h0, htraj, herr⟩ := hφ₀_s y₀ hy₀_mem 0 h0_mem
    refine ⟨T, hT, fun p ↦ u₀ (0, p.2), fun _ t ↦ φ₀ y₀ 0 t,
      hu₀_c.comp (continuous_const.prodMk continuous_snd),
      fun _ ↦ hu₀_e 0, continuousOn_const, fun _ _ ↦ ⟨h0, htraj, ?_⟩⟩
    simpa using herr
  | k + 1, v, hv, y₀, δ, T_rem, hδ, hT_rem => by
    obtain ⟨T₁, hT₁, u₁, Φ₁, hu₁_c, hu₁_e, hΦ₁_c, hΦ₁_s⟩ :=
      multi_fastSteerable_approx k (v := Fin.init v) (fun j ↦ hv j.castSucc)
        y₀ (half_pos hδ) (half_pos hT_rem)
    let M₁ : ℝ := ‖y₀‖ + (∑ j : Fin k, ‖v j.castSucc‖) + δ / 2
    have hM₁ : 0 ≤ M₁ := by
      dsimp [M₁]
      have _hsum : 0 ≤ ∑ j : Fin k, ‖v j.castSucc‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    obtain ⟨T₂, hT₂, u₂, φ₂, hu₂_c, hu₂_e, hφ₂_c, hφ₂_s⟩ :=
      isFastSteerable_iff.mp (hv (Fin.last k)) hM₁ (half_pos hδ) (half_pos hT_rem)
    let initMap : (Fin (k + 1) → ℝ) → (Fin k → ℝ) := Fin.init
    have hinit_cont : Continuous initMap := continuous_pi fun j ↦ continuous_apply j.castSucc
    have hlast_cont : Continuous (fun ξ : Fin (k + 1) → ℝ ↦ ξ (Fin.last k)) :=
      continuous_apply (Fin.last k)
    let u : (Fin (k + 1) → ℝ) × ℝ → Fin m → ℝ :=
      fun p ↦ concatControlAffine T₁
        (fun t ↦ u₁ (Fin.init p.1, t)) (fun t ↦ u₂ (p.1 (Fin.last k), t)) p.2
    let Φ : (Fin (k + 1) → ℝ) → ℝ → Fin n → ℝ :=
      fun ξ t ↦ concatControlAffine T₁
        (Φ₁ (Fin.init ξ)) (φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k))) t
    have hu_c : Continuous u :=
      continuous_concatControlAffine_param T₁
        (hu₁_c.comp ((hinit_cont.comp continuous_fst).prodMk continuous_snd))
        (hu₂_c.comp ((hlast_cont.comp continuous_fst).prodMk continuous_snd))
        fun ξ ↦ (hu₁_e (Fin.init ξ)).2.trans (hu₂_e (ξ (Fin.last k))).1.symm
    have hinit_ball : ∀ ξ ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1,
        Fin.init ξ ∈ Metric.closedBall (0 : Fin k → ℝ) 1 ∧
          ξ (Fin.last k) ∈ Set.Icc (-1 : ℝ) 1 := by
      intro ξ hξ
      have hξ_norm : ∀ p : Fin (k + 1), ‖ξ p‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mp (by simpa [Metric.mem_closedBall] using hξ)
      refine ⟨?_, abs_le.mp (by simpa [Real.norm_eq_abs] using hξ_norm (Fin.last k))⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      exact hξ_norm j.castSucc
    have hΦ₁_mem_M₁ : ∀ ξ ∈ Metric.closedBall (0 : Fin (k + 1) → ℝ) 1,
        Φ₁ (Fin.init ξ) T₁ ∈ Metric.closedBall (0 : Fin n → ℝ) M₁ := by
      intro ξ hξ
      obtain ⟨hξ_init, _⟩ := hinit_ball ξ hξ
      have herr₁ := (hΦ₁_s (Fin.init ξ) hξ_init).2.2
      have hξ_init_norm : ∀ j : Fin k, |Fin.init ξ j| ≤ 1 := fun j ↦ by
        have hle := (pi_norm_le_iff_of_nonneg zero_le_one).mp
          (by simpa [Metric.mem_closedBall] using hξ_init) j
        simpa [Real.norm_eq_abs] using hle
      have hsum_le : ‖∑ j : Fin k, Fin.init ξ j • Fin.init v j‖ ≤
          ∑ j : Fin k, ‖v j.castSucc‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        dsimp [Fin.init]
        calc
          |ξ j.castSucc| * ‖v j.castSucc‖ ≤ 1 * ‖v j.castSucc‖ :=
              mul_le_mul_of_nonneg_right (hξ_init_norm j) (norm_nonneg _)
          _ = ‖v j.castSucc‖ := one_mul _
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖Φ₁ (Fin.init ξ) T₁‖
          = ‖(y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j) +
              (Φ₁ (Fin.init ξ) T₁ - (y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j))‖ := by
                abel_nf
        _ ≤ ‖y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j‖ +
              ‖Φ₁ (Fin.init ξ) T₁ - (y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j)‖ :=
                norm_add_le _ _
        _ ≤ (‖y₀‖ + ‖∑ j : Fin k, Fin.init ξ j • Fin.init v j‖) + δ / 2 :=
              add_le_add (norm_add_le _ _) herr₁
        _ ≤ M₁ := by dsimp [M₁]; linarith
    refine ⟨T₁ + T₂, ⟨by linarith [hT₁.1, hT₂.1], by linarith [hT₁.2, hT₂.2]⟩, u, Φ, hu_c,
      ?_, ?_, ?_⟩
    · intro ξ
      have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
      simp [u, hT₁.1.le, hgt, (hu₁_e (Fin.init ξ)).1, (hu₂_e (ξ (Fin.last k))).2]
    · have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
      have heq : (fun ξ : Fin (k + 1) → ℝ ↦ Φ ξ (T₁ + T₂)) =
          fun ξ : Fin (k + 1) → ℝ ↦ φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ := by
        ext ξ i; simp [Φ, hgt]
      rw [heq]
      have hc_init : ContinuousOn (fun ξ : Fin (k + 1) → ℝ ↦ Φ₁ (Fin.init ξ) T₁)
          (Metric.closedBall 0 1) :=
        hΦ₁_c.comp hinit_cont.continuousOn fun ξ hξ ↦ (hinit_ball ξ hξ).1
      exact hφ₂_c.comp (hc_init.prodMk hlast_cont.continuousOn)
        fun ξ hξ ↦ ⟨hΦ₁_mem_M₁ ξ hξ, (hinit_ball ξ hξ).2⟩
    · intro ξ hξ
      obtain ⟨hξ_init, hξ_last⟩ := hinit_ball ξ hξ
      obtain ⟨hΦ₁_0, htraj₁, herr₁⟩ := hΦ₁_s (Fin.init ξ) hξ_init
      obtain ⟨hφ₂_0, htraj₂, herr₂⟩ := hφ₂_s (Φ₁ (Fin.init ξ) T₁) (hΦ₁_mem_M₁ ξ hξ)
        (ξ (Fin.last k)) hξ_last
      have hgt : T₁ < T₁ + T₂ := by linarith [hT₂.1]
      refine ⟨by simp [Φ, hT₁.1.le, hΦ₁_0],
        isControlAffineTrajectoryOn_concatControlAffine hT₁.1 hT₂.1 htraj₁ htraj₂ hφ₂_0.symm
          (hu₁_e (Fin.init ξ)).2 (hu₂_e (ξ (Fin.last k))).1, ?_⟩
      have hend : Φ ξ (T₁ + T₂) = φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ := by
        simp [Φ, hgt]
      rw [hend, Fin.sum_univ_castSucc]
      have hsplit :
          φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ -
            (y₀ + ((∑ i : Fin k, ξ i.castSucc • v i.castSucc) +
              ξ (Fin.last k) • v (Fin.last k))) =
          (φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ -
            (Φ₁ (Fin.init ξ) T₁ + ξ (Fin.last k) • v (Fin.last k))) +
          (Φ₁ (Fin.init ξ) T₁ - (y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j)) := by
        dsimp [Fin.init]; abel
      rw [hsplit]
      calc
        ‖(φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ -
            (Φ₁ (Fin.init ξ) T₁ + ξ (Fin.last k) • v (Fin.last k))) +
            (Φ₁ (Fin.init ξ) T₁ - (y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j))‖
          ≤ ‖φ₂ (Φ₁ (Fin.init ξ) T₁) (ξ (Fin.last k)) T₂ -
              (Φ₁ (Fin.init ξ) T₁ + ξ (Fin.last k) • v (Fin.last k))‖ +
            ‖Φ₁ (Fin.init ξ) T₁ - (y₀ + ∑ j : Fin k, Fin.init ξ j • Fin.init v j)‖ :=
              norm_add_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add herr₂ herr₁
        _ = δ := add_halves δ

private lemma exists_small_time_steering {d n m : ℕ} {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (htop : fastSteerableSubmodule 𝒜 B = ⊤)
    (x₀ x₁ : Fin n → ℝ) {T_max : ℝ} (hT_max : 0 < T_max) :
    ∃ T ∈ Set.Ioc 0 T_max,
      ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
        u 0 = 0 ∧ u T = 0 ∧
        IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B x u 0 T ∧
        x 0 = x₀ ∧ x T = x₁ := by
  have hall : ∀ w : Fin n → ℝ, IsFastSteerable 𝒜 B w := fun w ↦ by
    rw [← mem_fastSteerableSubmodule_iff, htop]
    exact Submodule.mem_top
  obtain ⟨T₀, hT₀, u₀, φ₀, _, hu₀_e, _, hφ₀_s⟩ :=
    isFastSteerable_iff.mp (hall (x₁ - x₀)) (norm_nonneg x₀)
      (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hT_max)
  have hx₀_mem : x₀ ∈ Metric.closedBall (0 : Fin n → ℝ) ‖x₀‖ := by simp [Metric.mem_closedBall]
  have h1_mem : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  obtain ⟨hφ₀_0, htraj₀, herr₀⟩ := hφ₀_s x₀ hx₀_mem 1 h1_mem
  let a' : Fin n → ℝ := φ₀ x₀ 1 T₀
  have ha'_dist : ‖x₁ - a'‖ ≤ 1 / 2 := by
    rw [norm_sub_rev]
    simpa [a'] using herr₀
  let basisVec : Fin n → Fin n → ℝ := fun j ↦ Pi.single j 1
  obtain ⟨T₁, hT₁, u₁, Φ₁, _, hu₁_e, hΦ₁_c, hΦ₁_s⟩ :=
    multi_fastSteerable_approx n (v := basisVec) (fun j ↦ hall (basisVec j))
      a' (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hT_max)
  have hsum_basis : ∀ ξ : Fin n → ℝ, (∑ j : Fin n, ξ j • basisVec j) = ξ := by
    intro ξ; ext i; simp [basisVec, Pi.single_apply]
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun ξ ↦ ξ + x₁ - Φ₁ ξ T₁
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (continuousOn_id.add continuousOn_const).sub hΦ₁_c
  have hg_maps : Set.MapsTo g (Metric.closedBall (0 : Fin n → ℝ) 1)
      (Metric.closedBall (0 : Fin n → ℝ) 1) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_zero_right]
    have herr₁ := (hΦ₁_s ξ hξ).2.2
    rw [hsum_basis ξ] at herr₁
    have hsplit : g ξ = (x₁ - a') - (Φ₁ ξ T₁ - (a' + ξ)) := by dsimp [g]; abel
    rw [hsplit]
    calc
      ‖(x₁ - a') - (Φ₁ ξ T₁ - (a' + ξ))‖
        ≤ ‖x₁ - a'‖ + ‖Φ₁ ξ T₁ - (a' + ξ)‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add ha'_dist herr₁
      _ = 1 := by norm_num
  let f_map : C(Metric.closedBall (0 : Fin n → ℝ) 1, Metric.closedBall (0 : Fin n → ℝ) 1) :=
    ⟨hg_maps.restrict g _ _, hg_cont.mapsToRestrict hg_maps⟩
  obtain ⟨ξ_star, hξ_star⟩ :=
    TauCeti.brouwerFixedPoint_closedBall (0 : Fin n → ℝ) zero_le_one f_map
  have hfix : g ξ_star.val = ξ_star.val := congrArg Subtype.val hξ_star
  have hhit : Φ₁ ξ_star.val T₁ = x₁ := by
    dsimp [g] at hfix
    ext i
    have hi := congrFun hfix i
    simp only [Pi.sub_apply, Pi.add_apply] at hi
    linarith
  obtain ⟨hΦ₁_0, htraj₁, _⟩ := hΦ₁_s ξ_star.val ξ_star.property
  let x_tot : ℝ → Fin n → ℝ := concatControlAffine T₀ (φ₀ x₀ 1) (Φ₁ ξ_star.val)
  let u_tot : ℝ → Fin m → ℝ :=
    concatControlAffine T₀ (fun t ↦ u₀ (1, t)) (fun t ↦ u₁ (ξ_star.val, t))
  have hgt : T₀ < T₀ + T₁ := by linarith [hT₁.1]
  refine ⟨T₀ + T₁, ⟨by linarith [hT₀.1, hT₁.1], by linarith [hT₀.2, hT₁.2]⟩,
    x_tot, u_tot,
    by simp [u_tot, hT₀.1.le, (hu₀_e 1).1],
    by simp [u_tot, hgt, (hu₁_e ξ_star.val).2],
    isControlAffineTrajectoryOn_concatControlAffine hT₀.1 hT₁.1 htraj₀ htraj₁ hΦ₁_0.symm
      (hu₀_e 1).2 (hu₁_e ξ_star.val).1,
    by simp [x_tot, hT₀.1.le, hφ₀_0],
    by simp [x_tot, hgt, hhit]⟩

/-- **Jurdjevic–Kupka odd-degree polynomial controllability theorem**
(V. Jurdjevic and I. Kupka, *Mathematische Annalen* **272** (1985), 361–368): if $d$ is an odd
natural number, `𝒜 : (Fin (d + 1) → Fin n) → ℝ` is an input-symmetric order-$(d + 1)$ cubical
tensor, and the multilinear reachability submodule `PaperLib.Dynamics.polyReachableSubmodule 𝒜 B`
spans $\mathbb{R}^n$, then the homogeneous polynomial control-affine system
$\dot{x} = P_{\mathcal{A}}(x) + B u$ is strongly controllable on $\mathbb{R}^n$. -/
theorem isStronglyControllable_of_odd_of_polyReachableSubmodule_eq_top
    {d n m : ℕ} (hd : Odd d) {𝒜 : (Fin (d + 1) → Fin n) → ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (h𝒜 : IsInputSymmetricTensor 𝒜)
    (hreach : polyReachableSubmodule 𝒜 B = ⊤) :
    IsStronglyControllable (polyHomogDrift 𝒜) B := by
  intro x₀ x₁ t₀ t₁ ht
  have hd1 : 1 ≤ d := by rcases hd with ⟨q, rfl⟩; omega
  have htop : fastSteerableSubmodule 𝒜 B = ⊤ :=
    top_unique (hreach ▸ polyReachableSubmodule_le_fastSteerableSubmodule_of_odd hd h𝒜)
  let Δt : ℝ := t₁ - t₀
  have _hΔt : 0 < Δt := sub_pos.mpr ht
  obtain ⟨T₁, hT₁, x_pre, u_pre, _, hu_pre_T, htraj_pre, hx_pre_0, hx_pre_T⟩ :=
    exists_small_time_steering htop x₀ 0 (by positivity : 0 < Δt / 3)
  obtain ⟨T₃, hT₃, x_post, u_post, hu_post_0, _, htraj_post, hx_post_0, hx_post_T⟩ :=
    exists_small_time_steering htop 0 x₁ (by positivity : 0 < Δt / 3)
  let T₂ : ℝ := Δt - T₁ - T₃
  have hT₂ : 0 < T₂ := by linarith [hT₁.2, hT₃.2]
  have htraj_wait : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B
      (fun _ : ℝ ↦ (0 : Fin n → ℝ)) (fun _ : ℝ ↦ (0 : Fin m → ℝ)) 0 T₂ := by
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    simpa [polyHomogDrift_zero hd1 𝒜] using
      hasDerivWithinAt_const t (Set.Icc 0 T₂) (0 : Fin n → ℝ)
  let x₁₂ : ℝ → Fin n → ℝ := concatControlAffine T₁ x_pre (fun _ ↦ 0)
  let u₁₂ : ℝ → Fin m → ℝ := concatControlAffine T₁ u_pre (fun _ ↦ 0)
  have htraj₁₂ : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B x₁₂ u₁₂ 0 (T₁ + T₂) :=
    isControlAffineTrajectoryOn_concatControlAffine hT₁.1 hT₂ htraj_pre htraj_wait
      hx_pre_T hu_pre_T rfl
  have hgt₁₂ : T₁ < T₁ + T₂ := by linarith [hT₂]
  have hx₁₂_end : x₁₂ (T₁ + T₂) = 0 := by simp [x₁₂, hgt₁₂]
  have hu₁₂_end : u₁₂ (T₁ + T₂) = 0 := by simp [u₁₂, hgt₁₂]
  let x_0Δ : ℝ → Fin n → ℝ := concatControlAffine (T₁ + T₂) x₁₂ x_post
  let u_0Δ : ℝ → Fin m → ℝ := concatControlAffine (T₁ + T₂) u₁₂ u_post
  have htraj_0Δ : IsControlAffineTrajectoryOn (polyHomogDrift 𝒜) B x_0Δ u_0Δ
      0 (T₁ + T₂ + T₃) :=
    isControlAffineTrajectoryOn_concatControlAffine (by linarith [hT₁.1, hT₂]) hT₃.1
      htraj₁₂ htraj_post (hx₁₂_end.trans hx_post_0.symm) hu₁₂_end hu_post_0
  have hsum_T : T₁ + T₂ + T₃ = Δt := by dsimp [T₂]; ring
  rw [hsum_T] at htraj_0Δ
  let x : ℝ → Fin n → ℝ := fun t ↦ x_0Δ (t - t₀)
  let u : ℝ → Fin m → ℝ := fun t ↦ u_0Δ (t - t₀)
  have hmaps_shift : Set.MapsTo (fun t : ℝ ↦ t - t₀) (Set.Icc t₀ t₁) (Set.Icc 0 Δt) :=
    fun t hts ↦ ⟨sub_nonneg.mpr hts.1, sub_le_sub_right hts.2 t₀⟩
  refine ⟨x, u, ⟨htraj_0Δ.1.comp (continuous_id.sub continuous_const).continuousOn hmaps_shift,
    fun t hts ↦ ?_⟩, ?_, ?_⟩
  · have hsub : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Set.Icc t₀ t₁) t :=
      ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
    have hd := (htraj_0Δ.2 (t - t₀) (hmaps_shift hts)).scomp t hsub hmaps_shift
    rw [one_smul] at hd
    exact hd
  · have h0_le12 : (0 : ℝ) ≤ T₁ + T₂ := by linarith [hT₁.1, hT₂]
    simp [x, x_0Δ, x₁₂, sub_self, h0_le12, hT₁.1.le, hx_pre_0]
  · have hgt_end : T₁ + T₂ < Δt := by linarith [hT₃.1, hsum_T]
    have hsub_end : Δt - (T₁ + T₂) = T₃ := by linarith [hsum_T]
    change x_0Δ Δt = x₁
    simp [x_0Δ, hgt_end, hsub_end, hx_post_T]

/-- **Necessary and sufficient algebraic criterion for odd-degree polynomial controllability**:
for odd $d$ and an input-symmetric order-$(d + 1)$ tensor `𝒜`, `(polyHomogDrift 𝒜, B)` is strongly
controllable on $\mathbb{R}^n$ if and only if `polyReachableSubmodule 𝒜 B = ⊤`. -/
theorem isStronglyControllable_polyHomogDrift_iff_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h𝒜 : IsInputSymmetricTensor 𝒜) :
    IsStronglyControllable (polyHomogDrift 𝒜) B ↔ polyReachableSubmodule 𝒜 B = ⊤ :=
  ⟨polyReachableSubmodule_eq_top_of_isStronglyControllable,
    isStronglyControllable_of_odd_of_polyReachableSubmodule_eq_top hd h𝒜⟩

/-- **Finite-horizon $(n - 1)$-step criterion for odd-degree polynomial controllability**:
for odd $d$ and input-symmetric `𝒜`, `(polyHomogDrift 𝒜, B)` is strongly controllable on
$\mathbb{R}^n$ if and only if `polyReachableSubmoduleUpTo 𝒜 B (n - 1) = ⊤`. -/
theorem isStronglyControllable_polyHomogDrift_iff_upTo_pred_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h𝒜 : IsInputSymmetricTensor 𝒜) :
    IsStronglyControllable (polyHomogDrift 𝒜) B ↔
      polyReachableSubmoduleUpTo 𝒜 B (n - 1) = ⊤ := by
  have hd1 : 1 ≤ d := by
    rcases hd with ⟨q, rfl⟩
    omega
  rw [polyReachableSubmoduleUpTo_pred_eq hd1 𝒜 B]
  exact isStronglyControllable_polyHomogDrift_iff_of_odd hd h𝒜

/-- **Rank criterion for odd-degree polynomial controllability**: for odd $d$ and input-symmetric
`𝒜`, `(polyHomogDrift 𝒜, B)` is strongly controllable on $\mathbb{R}^n$ if and only if
`Module.finrank ℝ (polyReachableSubmoduleUpTo 𝒜 B (n - 1)) = n`. -/
theorem isStronglyControllable_polyHomogDrift_iff_finrank_of_odd {d n m : ℕ} (hd : Odd d)
    {𝒜 : (Fin (d + 1) → Fin n) → ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (h𝒜 : IsInputSymmetricTensor 𝒜) :
    IsStronglyControllable (polyHomogDrift 𝒜) B ↔
      Module.finrank ℝ (polyReachableSubmoduleUpTo 𝒜 B (n - 1)) = n := by
  rw [isStronglyControllable_polyHomogDrift_iff_upTo_pred_of_odd hd h𝒜]
  refine ⟨fun htop ↦ ?_, fun hdim ↦ ?_⟩
  · rw [htop, finrank_top, Module.finrank_fin_fun]
  · exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hdim)

end JurdjevicKupka

/-! ### 2. Explicit cubic base cases -/

section CubicBaseCases

/-- Order-$4$ ($d = 3$) scalar cubic tensor on $\mathbb{R}^1$ with single entry `a : ℝ`. -/
@[expose]
def scalarCubicTensor (a : ℝ) : (Fin 4 → Fin 1) → ℝ :=
  fun _ ↦ a

/-- Evaluation of `PaperLib.Dynamics.scalarCubicTensor`. -/
@[simp, grind =]
lemma scalarCubicTensor_apply (a : ℝ) (idx : Fin 4 → Fin 1) :
    scalarCubicTensor a idx = a := by
  rfl

/-- $1 \times 1$ unit input matrix $[1] \in M_1(\mathbb{R})$. -/
@[expose]
def scalarUnitInput : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `PaperLib.Dynamics.scalarUnitInput`. -/
@[simp, grind =]
lemma scalarUnitInput_apply (i j : Fin 1) :
    scalarUnitInput i j = 1 := by
  rfl

/-- Input symmetry of `PaperLib.Dynamics.scalarCubicTensor`. -/
theorem isInputSymmetricTensor_scalarCubicTensor (a : ℝ) :
    IsInputSymmetricTensor (d := 3) (scalarCubicTensor a) := by
  intro _ _ _; rfl

/-- Full multilinear reachability at horizon $0$ for `(scalarCubicTensor a, scalarUnitInput)`. -/
theorem polyReachableSubmodule_scalarCubic_eq_top (a : ℝ) :
    polyReachableSubmodule (d := 3) (scalarCubicTensor a) scalarUnitInput = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  refine range_mulVecLin_le_polyReachableSubmodule (d := 3) (scalarCubicTensor a) scalarUnitInput
    ⟨y, ?_⟩
  ext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

/-- **Scalar cubic strong controllability** ($\dot{x}_0 = a x_0^3 + u_0$ on $\mathbb{R}^1$),
proved directly via affine interpolation and feedback cancellation. -/
theorem isStronglyControllable_scalarCubic (a : ℝ) :
    IsStronglyControllable (polyHomogDrift (d := 3) (scalarCubicTensor a)) scalarUnitInput := by
  intro x₀ x₁ t₀ t₁ ht
  let T : ℝ := t₁ - t₀
  have hT_ne : T ≠ 0 := (sub_pos.mpr ht).ne'
  let slope : ℝ := (x₁ 0 - x₀ 0) / T
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ x₀ 0 + slope * (t - t₀)
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ slope - a * (x t 0) ^ 3
  have hx_cont : Continuous fun t : ℝ ↦ x t 0 := by
    dsimp [x]
    fun_prop
  have hu_cont : Continuous u := by
    refine continuous_pi fun i ↦ ?_
    dsimp [u]
    fun_prop
  refine ⟨x, u, ⟨hu_cont.continuousOn, fun t _ ↦ ?_⟩, ?_, ?_⟩
  · have hd_global : HasDerivAt x (polyHomogDrift (d := 3) (scalarCubicTensor a) (x t) +
        scalarUnitInput *ᵥ u t) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      have hd0 : HasDerivAt (fun r : ℝ ↦ x₀ 0 + slope * (r - t₀)) slope t := by
        simpa [mul_one] using (((hasDerivAt_id t).sub_const t₀).const_mul slope).const_add (x₀ 0)
      refine hd0.congr_deriv ?_
      have hdrift : polyHomogDrift (d := 3) (scalarCubicTensor a) (x t) 0 = a * (x t 0) ^ 3 := by
        rw [polyHomogDrift_apply, Fintype.sum_subsingleton _ (fun _ : Fin 3 ↦ (0 : Fin 1))]
        simp only [scalarCubicTensor_apply, Fin.prod_univ_three]
        ring
      have hinp : (scalarUnitInput *ᵥ u t) 0 = u t 0 := by
        simp [Matrix.mulVec, dotProduct]
      change slope = polyHomogDrift (d := 3) (scalarCubicTensor a) (x t) 0 +
        (scalarUnitInput *ᵥ u t) 0
      rw [hdrift, hinp]
      dsimp [u]
      ring
    exact hd_global.hasDerivWithinAt
  · ext i
    fin_cases i
    simp [x]
  · ext i
    fin_cases i
    dsimp [x, slope, T]
    field_simp [hT_ne]
    ring

/-- Order-$4$ ($d = 3$) planar cubic integrator tensor on $\mathbb{R}^2$ with single nonzero entry
$\mathcal{A}(0, 0, 0, 1) = 1$, generating $\dot{x}_0 = 0$, $\dot{x}_1 = x_0^3$. -/
@[expose]
def planarCubicChainTensor : (Fin 4 → Fin 2) → ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1 else 0

/-- Evaluation of `PaperLib.Dynamics.planarCubicChainTensor`. -/
@[simp, grind =]
lemma planarCubicChainTensor_apply (idx : Fin 4 → Fin 2) :
    planarCubicChainTensor idx =
      if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1 else 0 := by
  rfl

/-- First-coordinate planar input matrix $B = [1, 0]^\top \in M_{2 \times 1}(\mathbb{R})$. -/
@[expose]
def planarFirstInput : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Entrywise evaluation of `PaperLib.Dynamics.planarFirstInput`. -/
@[simp, grind =]
lemma planarFirstInput_apply (i : Fin 2) (j : Fin 1) :
    planarFirstInput i j = if i = 0 then 1 else 0 := by
  rfl

/-- Input symmetry of `PaperLib.Dynamics.planarCubicChainTensor`. -/
theorem isInputSymmetricTensor_planarCubicChainTensor :
    IsInputSymmetricTensor (d := 3) planarCubicChainTensor := by
  intro σ idx i
  let sn₁ : Fin 4 → Fin 2 := Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) (idx ∘ σ) i
  let sn₂ : Fin 4 → Fin 2 := Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) idx i
  change planarCubicChainTensor sn₁ = planarCubicChainTensor sn₂
  simp only [planarCubicChainTensor]
  have h0 : (sn₁ 0 = 0 ∧ sn₁ 1 = 0 ∧ sn₁ 2 = 0) ↔ (sn₂ 0 = 0 ∧ sn₂ 1 = 0 ∧ sn₂ 2 = 0) := by
    have hall1 : (sn₁ 0 = 0 ∧ sn₁ 1 = 0 ∧ sn₁ 2 = 0) ↔ ∀ p : Fin 3, idx (σ p) = 0 := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      exact Iff.rfl
    have hall2 : (sn₂ 0 = 0 ∧ sn₂ 1 = 0 ∧ sn₂ 2 = 0) ↔ ∀ p : Fin 3, idx p = 0 := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      exact Iff.rfl
    rw [hall1, hall2]
    exact ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
  have h3a : sn₁ 3 = i := Fin.snoc_last (α := fun _ : Fin 4 ↦ Fin 2) i (idx ∘ σ)
  have h3b : sn₂ 3 = i := Fin.snoc_last (α := fun _ : Fin 4 ↦ Fin 2) i idx
  rw [h3a, h3b]
  by_cases hi : i = 1
  · simp only [hi, and_true]
    exact if_congr h0 rfl rfl
  · simp [hi]

/-- Explicit drift evaluation of `PaperLib.Dynamics.planarCubicChainTensor`:
$P_{\mathcal{A}}(x) = ![0, x_0^3]$. -/
theorem polyHomogDrift_planarCubicChainTensor (x : Fin 2 → ℝ) :
    polyHomogDrift (d := 3) planarCubicChainTensor x = ![0, (x 0) ^ 3] := by
  ext i
  fin_cases i
  · change polyHomogDrift (d := 3) planarCubicChainTensor x 0 = 0
    rw [polyHomogDrift_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hlast : Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) idx 0 3 = 0 :=
      Fin.snoc_last (α := fun _ : Fin 4 ↦ Fin 2) 0 idx
    have hne : Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) idx 0 3 ≠ 1 := by
      rw [hlast]; decide
    simp [planarCubicChainTensor, hne]
  · change polyHomogDrift (d := 3) planarCubicChainTensor x 1 = (x 0) ^ 3
    rw [polyHomogDrift_apply]
    have hsingle : ∀ idx : Fin 3 → Fin 2, idx ≠ 0 →
        planarCubicChainTensor (Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) idx 1) *
          ∏ p : Fin 3, x (idx p) = 0 := by
      intro idx hne
      have hnot : ¬ (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0) := by
        intro hall
        apply hne
        ext p
        fin_cases p <;> simp [hall]
      have hval : planarCubicChainTensor (Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) idx 1) = 0 := by
        unfold planarCubicChainTensor
        rw [ite_eq_right_iff]
        intro hc
        exact False.elim (hnot ⟨hc.1, hc.2.1, hc.2.2.1⟩)
      rw [hval, zero_mul]
    rw [Finset.sum_eq_single (0 : Fin 3 → Fin 2) (fun idx _ hne ↦ hsingle idx hne)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have hcond0 : planarCubicChainTensor
        (Fin.snoc (α := fun _ : Fin 4 ↦ Fin 2) (0 : Fin 3 → Fin 2) 1) = 1 := by
      unfold planarCubicChainTensor
      rw [ite_eq_left_iff]
      intro hc
      exact False.elim (hc ⟨rfl, rfl, rfl, rfl⟩)
    rw [hcond0, one_mul, Fin.prod_univ_three]
    change x 0 * x 0 * x 0 = x 0 ^ 3
    ring

/-- Full multilinear reachability at horizon $1$ for
`(planarCubicChainTensor, planarFirstInput)`. -/
theorem polyReachableSubmoduleUpTo_planarCubicChain_one :
    polyReachableSubmoduleUpTo (d := 3) planarCubicChainTensor planarFirstInput 1 = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  have he0 : (![1, 0] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 3) planarCubicChainTensor planarFirstInput 0 := by
    refine ⟨![1], ?_⟩
    ext i
    fin_cases i <;> simp [planarFirstInput, Matrix.mulVec, dotProduct]
  have he0' : (![1, 0] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 3) planarCubicChainTensor planarFirstInput 1 :=
    polyReachableSubmoduleUpTo_mono (d := 3) planarCubicChainTensor planarFirstInput
      (Nat.zero_le 1) he0
  have he1 : (![0, 1] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 3) planarCubicChainTensor planarFirstInput 1 := by
    have hmem := polyMultilinearEval_mem_polyReachableSubmoduleUpTo_succ (d := 3)
      planarCubicChainTensor planarFirstInput (v := fun _ ↦ ![1, 0]) (fun _ ↦ he0)
    have heval : polyMultilinearEval (d := 3) planarCubicChainTensor (fun _ ↦ ![1, 0]) =
        ![0, 1] := by
      change polyHomogDrift (d := 3) planarCubicChainTensor ![1, 0] = ![0, 1]
      rw [polyHomogDrift_planarCubicChainTensor]
      simp
    rwa [heval] at hmem
  have hy : y = y 0 • (![1, 0] : Fin 2 → ℝ) + y 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0') (Submodule.smul_mem _ _ he1)

/-- Full multilinear reachability `polyReachableSubmodule = ⊤` for the planar cubic integrator
chain. -/
theorem polyReachableSubmodule_planarCubicChain_eq_top :
    polyReachableSubmodule (d := 3) planarCubicChainTensor planarFirstInput = ⊤ := by
  rw [← polyReachableSubmoduleUpTo_pred_eq (by decide : 1 ≤ 3) planarCubicChainTensor
    planarFirstInput]
  exact polyReachableSubmoduleUpTo_planarCubicChain_one

/-- Every real cubic polynomial $p(\lambda) = c_3 \lambda^3 + c_2 \lambda^2 + c_1 \lambda + c_0$
with $c_3 > 0$ is surjective onto $\mathbb{R}$. -/
private lemma exists_cubic_eq_of_pos_lead {c₃ c₂ c₁ c₀ target : ℝ} (hc₃ : 0 < c₃) :
    ∃ x : ℝ, c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ = target := by
  let p : ℝ → ℝ := fun x ↦ c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀
  have hp_cont : Continuous p := by
    dsimp [p]
    fun_prop
  let M : ℝ := (|c₂| + |c₁| + |c₀ - target| + 1) / c₃ + 1
  have hM_ge_one : 1 ≤ M := by
    have hdiv_nonneg : 0 ≤ (|c₂| + |c₁| + |c₀ - target| + 1) / c₃ :=
      div_nonneg (by positivity) hc₃.le
    linarith
  have hM_bound : |c₂| + |c₁| + |c₀ - target| + 1 ≤ c₃ * M := by
    have h1 : c₃ * ((|c₂| + |c₁| + |c₀ - target| + 1) / c₃) =
        |c₂| + |c₁| + |c₀ - target| + 1 := mul_div_cancel₀ _ hc₃.ne'
    dsimp [M]
    nlinarith
  have hM_sq : M ^ 2 ≥ M := by nlinarith
  have hhigh : target ≤ p M := by
    have hb2 : -(|c₂| * M ^ 2) ≤ c₂ * M ^ 2 := by
      have := neg_abs_le c₂
      nlinarith
    have hb1 : -(|c₁| * M ^ 2) ≤ c₁ * M := by
      have hle1 : |c₁| * M ≤ |c₁| * M ^ 2 := by
        have := abs_nonneg c₁
        nlinarith
      have := neg_abs_le c₁
      nlinarith
    have hb0 : -(|c₀ - target| * M ^ 2) ≤ c₀ - target := by
      have hle0 : |c₀ - target| ≤ |c₀ - target| * M ^ 2 := by
        have := abs_nonneg (c₀ - target)
        nlinarith
      have := neg_abs_le (c₀ - target)
      linarith
    have hmain : c₃ * M ^ 3 ≥ (|c₂| + |c₁| + |c₀ - target| + 1) * M ^ 2 := by
      calc
        c₃ * M ^ 3 = (c₃ * M) * M ^ 2 := by ring
        _ ≥ (|c₂| + |c₁| + |c₀ - target| + 1) * M ^ 2 := by nlinarith
    dsimp [p]
    nlinarith
  have hlow : p (-M) ≤ target := by
    have hb2 : c₂ * (-M) ^ 2 ≤ |c₂| * M ^ 2 := by
      have := le_abs_self c₂
      nlinarith
    have hb1 : c₁ * (-M) ≤ |c₁| * M ^ 2 := by
      have hle1 : |c₁| * M ≤ |c₁| * M ^ 2 := by
        have := abs_nonneg c₁
        nlinarith
      have := neg_abs_le c₁
      nlinarith
    have hb0 : c₀ - target ≤ |c₀ - target| * M ^ 2 := by
      have hle0 : |c₀ - target| ≤ |c₀ - target| * M ^ 2 := by
        have := abs_nonneg (c₀ - target)
        nlinarith
      have := le_abs_self (c₀ - target)
      linarith
    have hmain : (|c₂| + |c₁| + |c₀ - target| + 1) * M ^ 2 ≤ c₃ * M ^ 3 := by
      calc
        (|c₂| + |c₁| + |c₀ - target| + 1) * M ^ 2 ≤ (c₃ * M) * M ^ 2 := by nlinarith
        _ = c₃ * M ^ 3 := by ring
    have hneg_cube : (-M) ^ 3 = -(M ^ 3) := by ring
    dsimp [p]
    rw [hneg_cube]
    nlinarith
  have hmem : target ∈ Set.Icc (p (-M)) (p M) := ⟨hlow, hhigh⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hp_cont.continuousOn hmem
  exact ⟨x, hx⟩

private lemma integral_psi_cube :
    ∫ s in (0 : ℝ)..1, (s * (1 - s)) ^ 3 = (1 : ℝ) / 140 := by
  let F : ℝ → ℝ := fun s ↦ s ^ 4 / 4 - 3 * s ^ 5 / 5 + 3 * s ^ 6 / 6 - s ^ 7 / 7
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((s * (1 - s)) ^ 3) s := by
    intro s _
    dsimp [F]
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 4) (s ^ 3) s :=
      ((hasDerivAt_pow 4 s).div_const 4).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 5 / 5) (3 * s ^ 4) s :=
      (((hasDerivAt_pow 5 s).const_mul 3).div_const 5).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun r : ℝ ↦ 3 * r ^ 6 / 6) (3 * s ^ 5) s :=
      (((hasDerivAt_pow 6 s).const_mul 3).div_const 6).congr_deriv (by ring)
    have hd4 : HasDerivAt (fun r : ℝ ↦ r ^ 7 / 7) (s ^ 6) s :=
      ((hasDerivAt_pow 7 s).div_const 7).congr_deriv (by ring)
    exact (((hd1.sub hd2).add hd3).sub hd4).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun s : ℝ ↦ (s * (1 - s)) ^ 3) volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s * (1 - s)) ^ 3).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  norm_num

/-- **Planar cubic integrator strong controllability** ($\dot{x}_0 = u_0$,
$\dot{x}_1 = x_0^3$ on $\mathbb{R}^2$), proved directly via bubble interpolation and the
Intermediate Value Theorem. -/
theorem isStronglyControllable_planarCubicChain :
    IsStronglyControllable (polyHomogDrift (d := 3) planarCubicChainTensor) planarFirstInput := by
  intro x₀ x₁ t₀ t₁ ht
  let T : ℝ := t₁ - t₀
  have hT : 0 < T := sub_pos.mpr ht
  let α₀ : ℝ := x₀ 0
  let β₀ : ℝ := x₀ 1
  let α₁ : ℝ := x₁ 0
  let β₁ : ℝ := x₁ 1
  let ℓ : ℝ → ℝ := fun s ↦ (1 - s) * α₀ + s * α₁
  let ψ : ℝ → ℝ := fun s ↦ s * (1 - s)
  have hℓ_cont : Continuous ℓ := by dsimp [ℓ]; fun_prop
  have hψ_cont : Continuous ψ := by dsimp [ψ]; fun_prop
  let c₃ : ℝ := T * ∫ s in (0 : ℝ)..1, ψ s ^ 3
  let c₂ : ℝ := 3 * T * ∫ s in (0 : ℝ)..1, ℓ s * ψ s ^ 2
  let c₁ : ℝ := 3 * T * ∫ s in (0 : ℝ)..1, ℓ s ^ 2 * ψ s
  let c₀ : ℝ := T * ∫ s in (0 : ℝ)..1, ℓ s ^ 3
  have hc₃ : 0 < c₃ := by
    dsimp [c₃, ψ]
    rw [integral_psi_cube]
    linarith
  obtain ⟨lam, hlam⟩ := exists_cubic_eq_of_pos_lead (c₂ := c₂) (c₁ := c₁) (c₀ := c₀)
    (target := β₁ - β₀) hc₃
  let ξ : ℝ → ℝ := fun s ↦ ℓ s + lam * ψ s
  let ξ' : ℝ → ℝ := fun s ↦ (α₁ - α₀) + lam * (1 - 2 * s)
  have hξ_deriv : ∀ s : ℝ, HasDerivAt ξ (ξ' s) s := by
    intro s
    dsimp [ξ, ξ', ℓ, ψ]
    have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) s :=
      ((hasDerivAt_id s).const_sub 1).congr_deriv (by ring)
    have ha : HasDerivAt (fun r : ℝ ↦ (1 - r) * α₀) (-α₀) s :=
      (hsub.mul_const α₀).congr_deriv (by ring)
    have hb : HasDerivAt (fun r : ℝ ↦ r * α₁) α₁ s :=
      ((hasDerivAt_id s).mul_const α₁).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * α₀ + r * α₁) (α₁ - α₀) s :=
      (ha.add hb).congr_deriv (by ring)
    have hc : HasDerivAt (fun r : ℝ ↦ r * (1 - r)) (1 - 2 * s) s :=
      ((hasDerivAt_id s).mul hsub).congr_deriv (by simp; ring)
    exact hd1.add (hc.const_mul lam)
  let x_0 : ℝ → ℝ := fun t ↦ ξ ((t - t₀) / T)
  have hx0_cont : Continuous x_0 := by
    have hξc : Continuous ξ := continuous_iff_continuousAt.mpr fun s ↦ (hξ_deriv s).continuousAt
    exact hξc.comp ((continuous_id.sub continuous_const).div_const T)
  let x_1 : ℝ → ℝ := fun t ↦ β₀ + ∫ τ in t₀..t, (x_0 τ) ^ 3
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![x_0 t, x_1 t]
  let u : ℝ → Fin 1 → ℝ := fun t _ ↦ ξ' ((t - t₀) / T) / T
  have hu_cont : Continuous u := by
    refine continuous_pi fun _ ↦ ?_
    dsimp [u, ξ']
    fun_prop
  refine ⟨x, u, ⟨hu_cont.continuousOn, fun t _ ↦ ?_⟩, ?_, ?_⟩
  · have hd_global : HasDerivAt x
        (polyHomogDrift (d := 3) planarCubicChainTensor (x t) + planarFirstInput *ᵥ u t) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · have hs_deriv : HasDerivAt (fun r : ℝ ↦ (r - t₀) / T) (1 / T) t :=
          ((hasDerivAt_id t).sub_const t₀).div_const T
        have hd0_raw : HasDerivAt (ξ ∘ fun r : ℝ ↦ (r - t₀) / T)
            (ξ' ((t - t₀) / T) * (1 / T)) t :=
          (hξ_deriv ((t - t₀) / T)).comp t hs_deriv
        have hd0 : HasDerivAt x_0 (ξ' ((t - t₀) / T) / T) t :=
          hd0_raw.congr_deriv (by ring)
        refine hd0.congr_deriv ?_
        change ξ' ((t - t₀) / T) / T =
          (polyHomogDrift (d := 3) planarCubicChainTensor (x t) + planarFirstInput *ᵥ u t) 0
        rw [Pi.add_apply, polyHomogDrift_planarCubicChainTensor]
        simp [planarFirstInput, Matrix.mulVec, dotProduct, u]
      · have hcube_cont : Continuous fun τ : ℝ ↦ (x_0 τ) ^ 3 := hx0_cont.pow 3
        have hd1 : HasDerivAt x_1 ((x_0 t) ^ 3) t :=
          (intervalIntegral.integral_hasDerivAt_right
            (hcube_cont.intervalIntegrable t₀ t)
            (hcube_cont.stronglyMeasurableAtFilter volume (nhds t))
            hcube_cont.continuousAt).const_add β₀
        refine hd1.congr_deriv ?_
        change (x_0 t) ^ 3 =
          (polyHomogDrift (d := 3) planarCubicChainTensor (x t) + planarFirstInput *ᵥ u t) 1
        rw [Pi.add_apply, polyHomogDrift_planarCubicChainTensor]
        simp [planarFirstInput, Matrix.mulVec, dotProduct, x]
    exact hd_global.hasDerivWithinAt
  · ext i
    fin_cases i
    · change ξ ((t₀ - t₀) / T) = α₀
      simp [ξ, ℓ, ψ]
    · change β₀ + ∫ τ in t₀..t₀, (x_0 τ) ^ 3 = β₀
      simp
  · ext i
    fin_cases i
    · change ξ ((t₁ - t₀) / T) = α₁
      rw [div_self hT.ne']
      simp [ξ, ℓ, ψ]
    · have hchg : ∫ τ in t₀..t₁, (x_0 τ) ^ 3 = T * ∫ s in (0 : ℝ)..1, (ξ s) ^ 3 := by
        have hmul := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
          (f := fun τ : ℝ ↦ (x_0 τ) ^ 3) hT.ne' t₀
        have ha : T * 0 + t₀ = t₀ := by ring
        have hb : T * 1 + t₀ = t₁ := by dsimp [T]; ring
        rw [ha, hb, smul_eq_mul] at hmul
        have hcongr : (∫ s in (0 : ℝ)..1, (x_0 (T * s + t₀)) ^ 3) =
            ∫ s in (0 : ℝ)..1, (ξ s) ^ 3 := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          dsimp [x_0]
          have harg : (T * s + t₀ - t₀) / T = s := by
            rw [add_sub_cancel_right, mul_div_cancel_left₀ s hT.ne']
          rw [harg]
        rw [hcongr] at hmul
        calc
          ∫ τ in t₀..t₁, (x_0 τ) ^ 3 = T * (T⁻¹ * ∫ τ in t₀..t₁, (x_0 τ) ^ 3) := by
            rw [← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
          _ = T * ∫ s in (0 : ℝ)..1, (ξ s) ^ 3 := by rw [← hmul]
      have hexpand : T * ∫ s in (0 : ℝ)..1, (ξ s) ^ 3 =
          c₃ * lam ^ 3 + c₂ * lam ^ 2 + c₁ * lam + c₀ := by
        let g₁ : ℝ → ℝ := fun r ↦ lam ^ 3 * ψ r ^ 3
        let g₂ : ℝ → ℝ := fun r ↦ 3 * lam ^ 2 * (ℓ r * ψ r ^ 2)
        let g₃ : ℝ → ℝ := fun r ↦ 3 * lam * (ℓ r ^ 2 * ψ r)
        let g₄ : ℝ → ℝ := fun r ↦ ℓ r ^ 3
        have hpoly : (fun s : ℝ ↦ (ξ s) ^ 3) = fun s : ℝ ↦ (g₁ s + g₂ s) + (g₃ s + g₄ s) := by
          ext s
          dsimp [ξ, g₁, g₂, g₃, g₄]
          ring
        have hi₁ : IntervalIntegrable g₁ volume 0 1 :=
          (continuous_const.mul (hψ_cont.pow 3)).intervalIntegrable 0 1
        have hi₂ : IntervalIntegrable g₂ volume 0 1 :=
          (continuous_const.mul (hℓ_cont.mul (hψ_cont.pow 2))).intervalIntegrable 0 1
        have hi₃ : IntervalIntegrable g₃ volume 0 1 :=
          (continuous_const.mul ((hℓ_cont.pow 2).mul hψ_cont)).intervalIntegrable 0 1
        have hi₄ : IntervalIntegrable g₄ volume 0 1 :=
          (hℓ_cont.pow 3).intervalIntegrable 0 1
        rw [hpoly, intervalIntegral.integral_add (hi₁.add hi₂) (hi₃.add hi₄),
          intervalIntegral.integral_add hi₁ hi₂,
          intervalIntegral.integral_add hi₃ hi₄]
        dsimp [g₁, g₂, g₃, g₄, c₃, c₂, c₁, c₀]
        simp only [intervalIntegral.integral_const_mul]
        ring
      change β₀ + ∫ τ in t₀..t₁, (x_0 τ) ^ 3 = β₁
      rw [hchg, hexpand, hlam]
      ring

end CubicBaseCases

/-! ### 3. Planar quadratic sharpness counterexample ($d = 2$) -/

section QuadraticCounterexample

/-- Order-$3$ ($d = 2$) planar quadratic tensor on $\mathbb{R}^2$ with single nonzero entry
$\mathcal{A}_{\mathrm{quad}}(0, 0, 1) = 1$, generating $\dot{x}_0 = 0$, $\dot{x}_1 = x_0^2$. -/
@[expose]
def planarQuadChainTensor : (Fin 3 → Fin 2) → ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 then 1 else 0

/-- Evaluation of `PaperLib.Dynamics.planarQuadChainTensor`. -/
@[simp, grind =]
lemma planarQuadChainTensor_apply (idx : Fin 3 → Fin 2) :
    planarQuadChainTensor idx = if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 then 1 else 0 := by
  rfl

/-- Input symmetry of `PaperLib.Dynamics.planarQuadChainTensor`. -/
theorem isInputSymmetricTensor_planarQuadChainTensor :
    IsInputSymmetricTensor (d := 2) planarQuadChainTensor := by
  intro σ idx i
  let sn₁ : Fin 3 → Fin 2 := Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) (idx ∘ σ) i
  let sn₂ : Fin 3 → Fin 2 := Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) idx i
  change planarQuadChainTensor sn₁ = planarQuadChainTensor sn₂
  simp only [planarQuadChainTensor]
  have h0 : (sn₁ 0 = 0 ∧ sn₁ 1 = 0) ↔ (sn₂ 0 = 0 ∧ sn₂ 1 = 0) := by
    have hall1 : (sn₁ 0 = 0 ∧ sn₁ 1 = 0) ↔ ∀ p : Fin 2, idx (σ p) = 0 := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_one]
      exact Iff.rfl
    have hall2 : (sn₂ 0 = 0 ∧ sn₂ 1 = 0) ↔ ∀ p : Fin 2, idx p = 0 := by
      rw [Fin.forall_fin_succ, Fin.forall_fin_one]
      exact Iff.rfl
    rw [hall1, hall2]
    exact ⟨fun h p ↦ by simpa using h (σ.symm p), fun h p ↦ h (σ p)⟩
  have h2a : sn₁ 2 = i := Fin.snoc_last (α := fun _ : Fin 3 ↦ Fin 2) i (idx ∘ σ)
  have h2b : sn₂ 2 = i := Fin.snoc_last (α := fun _ : Fin 3 ↦ Fin 2) i idx
  rw [h2a, h2b]
  by_cases hi : i = 1
  · simp only [hi, and_true]
    exact if_congr h0 rfl rfl
  · simp [hi]

/-- Explicit drift evaluation of `PaperLib.Dynamics.planarQuadChainTensor`:
$P_{\mathcal{A}_{\mathrm{quad}}}(x) = ![0, x_0^2]$. -/
theorem polyHomogDrift_planarQuadChainTensor (x : Fin 2 → ℝ) :
    polyHomogDrift (d := 2) planarQuadChainTensor x = ![0, (x 0) ^ 2] := by
  ext i
  fin_cases i
  · change polyHomogDrift (d := 2) planarQuadChainTensor x 0 = 0
    rw [polyHomogDrift_apply]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hlast : Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) idx 0 2 = 0 :=
      Fin.snoc_last (α := fun _ : Fin 3 ↦ Fin 2) 0 idx
    have hne : Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) idx 0 2 ≠ 1 := by
      rw [hlast]; decide
    simp [planarQuadChainTensor, hne]
  · change polyHomogDrift (d := 2) planarQuadChainTensor x 1 = (x 0) ^ 2
    rw [polyHomogDrift_apply]
    have hsingle : ∀ idx : Fin 2 → Fin 2, idx ≠ 0 →
        planarQuadChainTensor (Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) idx 1) *
          ∏ p : Fin 2, x (idx p) = 0 := by
      intro idx hne
      have hnot : ¬ (idx 0 = 0 ∧ idx 1 = 0) := by
        intro hall
        apply hne
        ext p
        fin_cases p <;> simp [hall]
      have hval : planarQuadChainTensor (Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) idx 1) = 0 := by
        unfold planarQuadChainTensor
        rw [ite_eq_right_iff]
        intro hc
        exact False.elim (hnot ⟨hc.1, hc.2.1⟩)
      rw [hval, zero_mul]
    rw [Finset.sum_eq_single (0 : Fin 2 → Fin 2) (fun idx _ hne ↦ hsingle idx hne)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    have hcond0 : planarQuadChainTensor
        (Fin.snoc (α := fun _ : Fin 3 ↦ Fin 2) (0 : Fin 2 → Fin 2) 1) = 1 := by
      unfold planarQuadChainTensor
      rw [ite_eq_left_iff]
      intro hc
      exact False.elim (hc ⟨rfl, rfl, rfl⟩)
    rw [hcond0, one_mul, Fin.prod_univ_two]
    change x 0 * x 0 = x 0 ^ 2
    ring

/-- Full multilinear reachability at horizon $1$ for `(planarQuadChainTensor, planarFirstInput)`,
confirming that the algebraic Lie-bracket rank condition holds everywhere despite $d = 2$ being
even. -/
theorem polyReachableSubmoduleUpTo_planarQuadChain_one :
    polyReachableSubmoduleUpTo (d := 2) planarQuadChainTensor planarFirstInput 1 = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro y
  have he0 : (![1, 0] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 2) planarQuadChainTensor planarFirstInput 0 := by
    refine ⟨![1], ?_⟩
    ext i
    fin_cases i <;> simp [planarFirstInput, Matrix.mulVec, dotProduct]
  have he0' : (![1, 0] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 2) planarQuadChainTensor planarFirstInput 1 :=
    polyReachableSubmoduleUpTo_mono (d := 2) planarQuadChainTensor planarFirstInput
      (Nat.zero_le 1) he0
  have he1 : (![0, 1] : Fin 2 → ℝ) ∈
      polyReachableSubmoduleUpTo (d := 2) planarQuadChainTensor planarFirstInput 1 := by
    have hmem := polyMultilinearEval_mem_polyReachableSubmoduleUpTo_succ (d := 2)
      planarQuadChainTensor planarFirstInput (v := fun _ ↦ ![1, 0]) (fun _ ↦ he0)
    have heval : polyMultilinearEval (d := 2) planarQuadChainTensor (fun _ ↦ ![1, 0]) =
        ![0, 1] := by
      change polyHomogDrift (d := 2) planarQuadChainTensor ![1, 0] = ![0, 1]
      rw [polyHomogDrift_planarQuadChainTensor]
      simp
    rwa [heval] at hmem
  have hy : y = y 0 • (![1, 0] : Fin 2 → ℝ) + y 1 • (![0, 1] : Fin 2 → ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hy]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he0') (Submodule.smul_mem _ _ he1)

/-- Full multilinear reachability `polyReachableSubmodule = ⊤` for the planar quadratic chain. -/
theorem polyReachableSubmodule_planarQuadChain_eq_top :
    polyReachableSubmodule (d := 2) planarQuadChainTensor planarFirstInput = ⊤ := by
  rw [← polyReachableSubmoduleUpTo_pred_eq (by decide : 1 ≤ 2) planarQuadChainTensor
    planarFirstInput]
  exact polyReachableSubmoduleUpTo_planarQuadChain_one

/-- **Irreversible second-coordinate monotonicity for the planar quadratic system**: along every
control-affine trajectory $(x, u)$ of `(polyHomogDrift planarQuadChainTensor, planarFirstInput)` on
$[t_0, t_1]$ with $t_0 \le t_1$, one has $x(t_0)_1 \le x(t_1)_1$. -/
theorem second_coord_mono_of_planarQuadChain {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ}
    {t₀ t₁ : ℝ}
    (htraj : IsControlAffineTrajectoryOn (polyHomogDrift (d := 2) planarQuadChainTensor)
      planarFirstInput x u t₀ t₁)
    (ht : t₀ ≤ t₁) :
    x t₀ 1 ≤ x t₁ 1 := by
  let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  let g : ℝ → ℝ := fun t ↦ -x t 1
  let Bnd : ℝ → ℝ := fun _ ↦ -x t₀ 1
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    (proj1.continuous.comp_continuousOn htraj.continuousOn_state).neg
  have hg_deriv : ∀ t ∈ Set.Ico t₀ t₁, HasDerivWithinAt g (-(x t 0) ^ 2) (Set.Ici t) t := by
    intro t hts
    have hd_icc := proj1.hasFDerivAt.comp_hasDerivWithinAt t
      (htraj.hasDerivWithinAt ⟨hts.1, hts.2.le⟩)
    have hd_right : HasDerivWithinAt (fun r : ℝ ↦ x r 1)
        ((polyHomogDrift (d := 2) planarQuadChainTensor (x t) + planarFirstInput *ᵥ u t) 1)
        (Set.Ici t) t :=
      hd_icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hts)
    have hd_val : (polyHomogDrift (d := 2) planarQuadChainTensor (x t) +
        planarFirstInput *ᵥ u t) 1 = (x t 0) ^ 2 := by
      rw [Pi.add_apply, polyHomogDrift_planarQuadChainTensor]
      simp [planarFirstInput, Matrix.mulVec, dotProduct]
    rw [hd_val] at hd_right
    exact hd_right.neg
  have hle := image_le_of_deriv_right_le_deriv_boundary (B := Bnd) (B' := fun _ ↦ 0)
    hg_cont hg_deriv (le_rfl : g t₀ ≤ Bnd t₀) continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Set.Ici t) (-x t₀ 1))
    (fun t _ ↦ neg_nonpos.mpr (sq_nonneg (x t 0)))
    ⟨ht, le_rfl⟩
  dsimp [g, Bnd] at hle
  linarith

/-- **Failure of strong controllability for the planar quadratic chain** ($\dot{x}_0 = u_0$,
$\dot{x}_1 = x_0^2$): $(0, 0)$ cannot be steered to $(0, -1)$ on $[0, 1]$. -/
theorem not_isStronglyControllable_planarQuadChain :
    ¬ IsStronglyControllable (polyHomogDrift (d := 2) planarQuadChainTensor) planarFirstInput := by
  intro hctrl
  obtain ⟨x, u, htraj, hx0, hx1⟩ := hctrl ![0, 0] ![0, -1] zero_lt_one
  have hle := second_coord_mono_of_planarQuadChain htraj zero_le_one
  rw [hx0, hx1] at hle
  norm_num at hle

/-- **Sharpness of the odd-degree hypothesis in the Jurdjevic–Kupka theorem**: there exists an
even degree $d = 2$, an input-symmetric tensor `𝒜` on $\mathbb{R}^2$, and an input matrix `B` such
that `polyReachableSubmodule 𝒜 B = ⊤`, yet `(polyHomogDrift 𝒜, B)` is *not* strongly
controllable. -/
theorem exists_even_inputSymmetric_polyReachableSubmodule_eq_top_not_controllable :
    ∃ (𝒜 : (Fin 3 → Fin 2) → ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      Even 2 ∧ IsInputSymmetricTensor (d := 2) 𝒜 ∧ polyReachableSubmodule (d := 2) 𝒜 B = ⊤ ∧
        ¬ IsStronglyControllable (polyHomogDrift (d := 2) 𝒜) B :=
  ⟨planarQuadChainTensor, planarFirstInput, even_two,
    isInputSymmetricTensor_planarQuadChainTensor, polyReachableSubmodule_planarQuadChain_eq_top,
    not_isStronglyControllable_planarQuadChain⟩

end QuadraticCounterexample

end PaperLib.Dynamics
