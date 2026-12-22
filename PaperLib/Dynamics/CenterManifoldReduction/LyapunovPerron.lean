module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.CenterDuhamel
public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.HyperbolicGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Vanderbauwhede--Iooss Center Manifold Existence, Flow Invariance, and Origin Tangency

Global Lipschitz center manifold existence, complete exponentially bounded trajectory
characterization, global flow invariance, equilibrium pinning, and origin tangency via the
two-sided exponentially weighted Lyapunov--Perron contraction operator.

## Main declarations

* `Dynamics.ExpWeightedMap.compLipschitz`, `Dynamics.lipschitzWith_of_contDiff_one_norm_fderiv_le`:
  weighted composition with Lipschitz maps and `C¹` derivative-bound Lipschitz criterion.
* `Dynamics.lyapunovPerronOp`, `Dynamics.contractingWith_lyapunovPerronOp`,
  `Dynamics.centerManifoldTrajectory`, `Dynamics.centerManifoldGraph`: the center
  Lyapunov--Perron operator on `Dynamics.ExpWeightedMap η (Ec × Eh)`, its contraction property
  with spectral-gap constant `max (Kc * Lc / (η - γ)) (2 * Kh * Lh / (α - η)) < 1`, the unique
  fixed-point trajectory family `z_ξ^*`, and the center manifold graph map `h ξ := (z_ξ^* 0).2`.
* `Dynamics.norm_centerManifoldTrajectory_sub_le`, `Dynamics.norm_centerManifoldGraph_sub_le`,
  `Dynamics.hasDerivAt_centerManifoldTrajectory`, `Dynamics.centerManifoldTrajectory_apply_zero`,
  `Dynamics.eq_centerManifoldTrajectory_iff`, `Dynamics.timeShift_centerManifoldTrajectory`,
  `Dynamics.centerManifoldTrajectory_mem_centerGraph`,
  `Dynamics.hasDerivAt_centerManifoldTrajectory_fst`,
  `Dynamics.centerManifoldTrajectory_zero`, `Dynamics.centerManifoldGraph_zero`,
  `Dynamics.hasFDerivAt_centerManifoldGraph_zero`: quantitative Lipschitz bounds, global ODE
  satisfaction, complete `ExpWeightedMap` trajectory characterization, global flow invariance,
  equilibrium pinning, and origin tangency.

## References

* Christoffer R. Heckman, Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
  fluctuation approach*, arXiv:1307.7581 (2013) (source licensed under CC-PDDC).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### Part 1: Lyapunov--Perron operator, contraction, and global Lipschitz center manifold -/

section WeightedComposition

/-- Composition of a globally Lipschitz map `f : X → Y` with `z : ExpWeightedMap η X`
for `0 ≤ η`. -/
@[expose] noncomputable def ExpWeightedMap.compLipschitz {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {η : ℝ} (hη : 0 ≤ η) {f : X → Y} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z : ExpWeightedMap η X) : ExpWeightedMap η Y :=
  ExpWeightedMap.mkOfBound (fun t ↦ f (z t)) (hf.continuous.comp (map_continuous z))
    (‖f 0‖ + (L : ℝ) * ‖z‖) fun t ↦ by
      have hexp1 : Real.exp (-η * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      have hlip : ‖f (z t) - f 0‖ ≤ (L : ℝ) * ‖z t‖ := by
        simpa [dist_eq_norm] using hf.dist_le_mul (z t) 0
      calc Real.exp (-η * |t|) * ‖f (z t)‖
          ≤ Real.exp (-η * |t|) * (‖f 0‖ + ‖f (z t) - f 0‖) := by
            gcongr; simpa [sub_add_cancel] using norm_add_le (f 0) (f (z t) - f 0)
        _ ≤ Real.exp (-η * |t|) * (‖f 0‖ + (L : ℝ) * ‖z t‖) := by gcongr
        _ = Real.exp (-η * |t|) * ‖f 0‖ + (L : ℝ) * (Real.exp (-η * |t|) * ‖z t‖) := by ring
        _ ≤ 1 * ‖f 0‖ + (L : ℝ) * ‖z‖ := by gcongr; exact z.exp_neg_mul_norm_apply_le t
        _ = ‖f 0‖ + (L : ℝ) * ‖z‖ := by ring

/-- Definitional expansion of `Dynamics.ExpWeightedMap.compLipschitz`. -/
theorem ExpWeightedMap.compLipschitz_def {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {η : ℝ} (hη : 0 ≤ η) {f : X → Y} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z : ExpWeightedMap η X) :
    (ExpWeightedMap.compLipschitz hη hf z : ℝ → Y) = fun t ↦ f (z t) := rfl

@[simp, grind =]
theorem ExpWeightedMap.compLipschitz_apply {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {η : ℝ} (hη : 0 ≤ η) {f : X → Y} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z : ExpWeightedMap η X) (t : ℝ) :
    ExpWeightedMap.compLipschitz hη hf z t = f (z t) := rfl

/-- Weighted Lipschitz estimate for `Dynamics.ExpWeightedMap.compLipschitz`. -/
theorem ExpWeightedMap.norm_compLipschitz_sub_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] {η : ℝ} (hη : 0 ≤ η) {f : X → Y} {L : ℝ≥0}
    (hf : LipschitzWith L f) (z₁ z₂ : ExpWeightedMap η X) :
    ‖ExpWeightedMap.compLipschitz hη hf z₁ - ExpWeightedMap.compLipschitz hη hf z₂‖ ≤
      (L : ℝ) * ‖z₁ - z₂‖ :=
  ExpWeightedMap.norm_le.2 fun t ↦ by
    have hlip : ‖f (z₁ t) - f (z₂ t)‖ ≤ (L : ℝ) * ‖z₁ t - z₂ t‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul (z₁ t) (z₂ t)
    calc Real.exp (-η * |t|) * ‖(ExpWeightedMap.compLipschitz hη hf z₁ -
            ExpWeightedMap.compLipschitz hη hf z₂) t‖
        = Real.exp (-η * |t|) * ‖f (z₁ t) - f (z₂ t)‖ := rfl
      _ ≤ Real.exp (-η * |t|) * ((L : ℝ) * ‖z₁ t - z₂ t‖) := by gcongr
      _ = (L : ℝ) * (Real.exp (-η * |t|) * ‖(z₁ - z₂) t‖) := by rw [ExpWeightedMap.sub_apply]; ring
      _ ≤ (L : ℝ) * ‖z₁ - z₂‖ := by gcongr; exact (z₁ - z₂).exp_neg_mul_norm_apply_le t

/-- Every `C¹` map between real normed spaces with derivative bounded by `L` is `L`-Lipschitz. -/
theorem lipschitzWith_of_contDiff_one_norm_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : ℝ≥0} (hf : ContDiff ℝ 1 f) (hDf : ∀ w : E, ‖fderiv ℝ f w‖ ≤ (L : ℝ)) :
    LipschitzWith L f :=
  lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun w ↦ by
    exact_mod_cast hDf w

end WeightedComposition

section LyapunovPerron

variable {Ec Eh : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]
  [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]
  (Ac : Ec →L[ℝ] Ec) (Ah Ps : Eh →L[ℝ] Eh)
  {fc : Ec × Eh → Ec} {fh : Ec × Eh → Eh}
  {Kc Kh γ η α : ℝ} {Lc Lh : ℝ≥0}
  (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
  (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hγ : 0 ≤ γ) (hγη : γ < η) (hηα : η < α)
  (hfc : LipschitzWith Lc fc) (hfh : LipschitzWith Lh fh)

/-- The **center Lyapunov--Perron operator** `T_ξ : C_η(ℝ, Ec × Eh) → C_η(ℝ, Ec × Eh)` sending
`z` to `(E_c ξ + K_c (fc ∘ z), K_h (fh ∘ z))`. -/
@[expose] noncomputable def lyapunovPerronOp (ξ : Ec) (z : ExpWeightedMap η (Ec × Eh)) :
    ExpWeightedMap η (Ec × Eh) :=
  (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm
    (centerHomogeneousCLM Ac hKc hc hγη.le ξ +
      centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z),
     hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
      (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z))

/-- Definitional expansion of `Dynamics.lyapunovPerronOp`. -/
theorem lyapunovPerronOp_def (ξ : Ec) (z : ExpWeightedMap η (Ec × Eh)) :
    lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z =
      (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).symm
        (centerHomogeneousCLM Ac hKc hc hγη.le ξ +
          centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z),
         hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
          (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z)) := rfl

@[simp, grind =]
theorem lyapunovPerronOp_apply (ξ : Ec) (z : ExpWeightedMap η (Ec × Eh)) (t : ℝ) :
    lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z t =
      (NormedSpace.exp (t • Ac) ξ + centerDuhamelIntegral Ac (fun s ↦ fc (z s)) t,
       hyperbolicGreenIntegral Ah Ps (fun s ↦ fh (z s)) t) := rfl

/-- **Uniform contraction of the Lyapunov--Perron operator**: whenever
`θ = max (Kc * Lc / (η - γ)) (2 * Kh * Lh / (α - η)) < 1`, `lyapunovPerronOp ... ξ` is a
`ContractingWith (Real.toNNReal θ)` self-map on `ExpWeightedMap η (Ec × Eh)`. -/
theorem contractingWith_lyapunovPerronOp
    (hθ : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1) (ξ : Ec) :
    ContractingWith
      (Real.toNNReal (max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))))
      (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ) := by
  have hθ_nonneg : 0 ≤ max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) :=
    le_max_of_le_left (div_nonneg (mul_nonneg hKc Lc.coe_nonneg) (sub_pos.2 hγη).le)
  refine ⟨by exact_mod_cast (Real.coe_toNNReal _ hθ_nonneg).symm ▸ hθ,
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hθ_nonneg, dist_eq_norm, dist_eq_norm]
  set T := lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ
  have hfst : ‖(ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh (T z₁ - T z₂)).1‖ ≤
      Kc * (Lc : ℝ) / (η - γ) * ‖z₁ - z₂‖ := by
    have heq : (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh (T z₁ - T z₂)).1 =
        centerDuhamelCLM Ac hKc hc hγη
          (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z₁ -
            ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z₂) := by
      ext t
      simp only [T, ExpWeightedMap.prodLinearIsometryEquiv_apply_fst, ExpWeightedMap.sub_apply,
        Prod.fst_sub, lyapunovPerronOp_apply, map_sub, centerDuhamelCLM_apply]
      abel
    rw [heq]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_centerDuhamelCLM_le Ac hKc hc hγη)
      (ExpWeightedMap.norm_compLipschitz_sub_le (hγ.trans hγη.le) hfc z₁ z₂)
      (norm_nonneg _) (div_nonneg hKc (sub_pos.2 hγη).le))).trans_eq (by ring)
  have hsnd : ‖(ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh (T z₁ - T z₂)).2‖ ≤
      2 * Kh * (Lh : ℝ) / (α - η) * ‖z₁ - z₂‖ := by
    have heq : (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh (T z₁ - T z₂)).2 =
        hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
          (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₁ -
            ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₂) := by
      ext t
      simp only [T, ExpWeightedMap.prodLinearIsometryEquiv_apply_snd, ExpWeightedMap.sub_apply,
        Prod.snd_sub, lyapunovPerronOp_apply, map_sub, hyperbolicGreenCLM_apply]
      rfl
    rw [heq]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu (hγ.trans hγη.le) hηα)
      (ExpWeightedMap.norm_compLipschitz_sub_le (hγ.trans hγη.le) hfh z₁ z₂)
      (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.2 hηα).le))).trans_eq (by ring)
  rw [← (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).norm_map (T z₁ - T z₂), Prod.norm_def]
  exact max_le
    (hfst.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (hsnd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

section FixedPointFamily

variable (hθ : max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)) < 1)
include Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ

/-- The unique fixed-point trajectory `z_ξ^* ∈ C_η(ℝ, Ec × Eh)` of `lyapunovPerronOp ... ξ`. -/
@[expose] noncomputable def centerManifoldTrajectory (ξ : Ec) : ExpWeightedMap η (Ec × Eh) :=
  (contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ).fixedPoint _

/-- Definitional expansion of `Dynamics.centerManifoldTrajectory`. -/
theorem centerManifoldTrajectory_def (ξ : Ec) :
    centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ =
      (contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
        ξ).fixedPoint _ := rfl

/-- The **center manifold graph map** `h : Ec → Eh` given by `h ξ = (z_ξ^* 0).2`. -/
@[expose] noncomputable def centerManifoldGraph (ξ : Ec) : Eh :=
  (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ 0).2

/-- Definitional expansion of `Dynamics.centerManifoldGraph`. -/
theorem centerManifoldGraph_def (ξ : Ec) :
    centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ =
      (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ 0).2 := rfl

/-- Fixed-point identity for `Dynamics.centerManifoldTrajectory`. -/
theorem lyapunovPerronOp_centerManifoldTrajectory (ξ : Ec) :
    lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ
      (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ) =
      centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ :=
  (contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
    ξ).fixedPoint_isFixedPt

/-- Uniqueness of fixed points of `Dynamics.lyapunovPerronOp`. -/
theorem eq_centerManifoldTrajectory_of_isFixedPt {ξ : Ec} {z : ExpWeightedMap η (Ec × Eh)}
    (hz : lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z = z) :
    z = centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ :=
  (contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
    ξ).fixedPoint_unique hz

/-- At `t = 0`, `z_ξ^*` evaluates to `(ξ, h ξ)`. -/
@[simp, grind =]
theorem centerManifoldTrajectory_apply_zero (ξ : Ec) :
    centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ 0 =
      (ξ, centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ) := by
  have hfix := congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w 0).1)
    (lyapunovPerronOp_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ)
  exact Prod.ext (by simpa using hfix.symm) rfl

/-- Lipschitz dependence of `z_ξ^*` on `ξ`:
`‖z_ξ^* - z_ξ'^*‖ ≤ (Kc / (1 - θ)) * ‖ξ - ξ'‖`. -/
theorem norm_centerManifoldTrajectory_sub_le (ξ ξ' : Ec) :
    ‖centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ -
        centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ'‖ ≤
      Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))) * ‖ξ - ξ'‖ := by
  set θ := max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))
  have hθ_nonneg : 0 ≤ θ :=
    le_max_of_le_left (div_nonneg (mul_nonneg hKc Lc.coe_nonneg) (sub_pos.2 hγη).le)
  have hc₁ := contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  have hc₂ := contractingWith_lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ'
  have hdiff (z : ExpWeightedMap η (Ec × Eh)) :
      dist (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z)
        (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ' z) ≤ Kc * ‖ξ - ξ'‖ := by
    rw [dist_eq_norm, ← (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh).norm_map, Prod.norm_def]
    have heq₁ : (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh
        (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z -
          lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ' z)).1 =
        centerHomogeneousCLM Ac hKc hc hγη.le (ξ - ξ') := by
      ext t; simp only [ExpWeightedMap.prodLinearIsometryEquiv_apply_fst, ExpWeightedMap.sub_apply,
        Prod.fst_sub, lyapunovPerronOp_apply, centerHomogeneousCLM_apply, map_sub]; abel
    have heq₂ : (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh
        (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ z -
          lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ' z)).2 = 0 := by
      ext t; simp
    rw [heq₁, heq₂, norm_zero]
    exact max_le ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_centerHomogeneousCLM_le Ac hKc hc hγη.le) (norm_nonneg _)))
      (mul_nonneg hKc (norm_nonneg _))
  have hlip := hc₁.fixedPoint_lipschitz_in_map hc₂ hdiff
  rw [dist_eq_norm, Real.coe_toNNReal θ hθ_nonneg] at hlip
  exact hlip.trans_eq (by ring)

/-- Lipschitz bound on the center manifold graph map `h`:
`‖h ξ - h ξ'‖ ≤ (2 * Kh * Lh / (α - η)) * (Kc / (1 - θ)) * ‖ξ - ξ'‖`. -/
theorem norm_centerManifoldGraph_sub_le (ξ ξ' : Ec) :
    ‖centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ -
        centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ'‖ ≤
      (2 * Kh * (Lh : ℝ) / (α - η)) *
        (Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)))) *
        ‖ξ - ξ'‖ := by
  set z₁ := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  set z₂ := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ'
  have hfix₁ := lyapunovPerronOp_centerManifoldTrajectory
    Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  have hfix₂ := lyapunovPerronOp_centerManifoldTrajectory
    Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ'
  have hv_eq :
      centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ -
        centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ' =
      (hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
        (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₁ -
          ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₂)) 0 := by
    simp only [centerManifoldGraph_def, map_sub, ExpWeightedMap.sub_apply, hyperbolicGreenCLM_apply]
    rw [← congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w 0).2) hfix₁,
      ← congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w 0).2) hfix₂]; rfl
  rw [hv_eq]
  calc ‖(hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
          (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₁ -
            ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z₂)) 0‖
      ≤ (2 * Kh / (α - η)) * ((Lh : ℝ) * ‖z₁ - z₂‖) :=
        (ExpWeightedMap.norm_apply_zero_le _).trans <|
          (ContinuousLinearMap.le_opNorm _ _).trans <|
            mul_le_mul (norm_hyperbolicGreenCLM_le Ah Ps hKh hs hu (hγ.trans hγη.le) hηα)
              (ExpWeightedMap.norm_compLipschitz_sub_le (hγ.trans hγη.le) hfh z₁ z₂)
              (norm_nonneg _) (div_nonneg (by linarith) (sub_pos.2 hηα).le)
    _ = (2 * Kh * (Lh : ℝ) / (α - η)) * ‖z₁ - z₂‖ := by ring
    _ ≤ (2 * Kh * (Lh : ℝ) / (α - η)) *
          (Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))) *
            ‖ξ - ξ'‖) :=
        mul_le_mul_of_nonneg_left
          (norm_centerManifoldTrajectory_sub_le
            Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ ξ')
          (div_nonneg (mul_nonneg (by linarith) Lh.coe_nonneg) (sub_pos.2 hηα).le)
    _ = (2 * Kh * (Lh : ℝ) / (α - η)) *
          (Kc / (1 - max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η)))) *
          ‖ξ - ξ'‖ := by ring

/-- **Global differential satisfaction**: every fixed-point trajectory `z_ξ^*` solves the coupled
ODE `(z_ξ^*)'(t) = coupledVectorField Ac Ah fc fh (z_ξ^* t)` for all `t : ℝ`. -/
theorem hasDerivAt_centerManifoldTrajectory (ξ : Ec) (t : ℝ) :
    HasDerivAt
      (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ)
      (coupledVectorField Ac Ah fc fh
        (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ t)) t := by
  set z := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  have hfix := lyapunovPerronOp_centerManifoldTrajectory
    Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  have hfst_eq : (fun s ↦ (z s).1) =
      fun s ↦ centerHomogeneousCLM Ac hKc hc hγη.le ξ s +
        centerDuhamelCLM Ac hKc hc hγη (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z) s :=
    funext fun s ↦ (congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w s).1) hfix).symm
  have hsnd_eq : (fun s ↦ (z s).2) =
      fun s ↦ hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
        (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z) s :=
    funext fun s ↦ (congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w s).2) hfix).symm
  have hfst : HasDerivAt (fun s ↦ (z s).1) (Ac (z t).1 + fc (z t)) t := by
    have hz1 := congrFun hfst_eq t
    rw [hfst_eq]
    refine ((hasDerivAt_centerHomogeneousCLM Ac hKc hc hγη.le ξ t).add
      (hasDerivAt_centerDuhamelCLM Ac hKc hc hγη
        (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z) t)).congr_deriv ?_
    rw [hz1, map_add, ExpWeightedMap.compLipschitz_apply]; abel
  have hsnd : HasDerivAt (fun s ↦ (z s).2) (Ah (z t).2 + fh (z t)) t := by
    have hz2 := congrFun hsnd_eq t
    rw [hsnd_eq]
    refine (hasDerivAt_hyperbolicGreenCLM Ah Ps hKh hs hu (hγ.trans hγη.le) hηα
      (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z) t).congr_deriv ?_
    rw [hz2, ExpWeightedMap.compLipschitz_apply]
  exact hfst.prodMk hsnd

/-- **Complete `ExpWeightedMap` trajectory characterization**: when `Ah` commutes with `Ps`,
a curve `z : ExpWeightedMap η (Ec × Eh)` solves the coupled ODE everywhere on `ℝ` iff
`z = z_{(z 0).1}^*`. -/
theorem eq_centerManifoldTrajectory_iff (hAhPs : Commute Ah Ps)
    (z : ExpWeightedMap η (Ec × Eh)) :
    (∀ t : ℝ, HasDerivAt z (coupledVectorField Ac Ah fc fh (z t)) t) ↔
      z = centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ (z 0).1 := by
  constructor
  · intro hz
    apply eq_centerManifoldTrajectory_of_isFixedPt
    have hu_eq := (eq_centerHomogeneousCLM_add_centerDuhamelCLM_iff Ac hKc hc hγη
      (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfc z)
      (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh z).1 (z 0).1).1
      ⟨rfl, fun t ↦ (ContinuousLinearMap.fst ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t (hz t)⟩
    have hv_eq := (eq_hyperbolicGreenCLM_iff Ah Ps hKh hs hu hAhPs (hγ.trans hγη.le) hηα
      (ExpWeightedMap.compLipschitz (hγ.trans hγη.le) hfh z)
      (ExpWeightedMap.prodLinearIsometryEquiv η Ec Eh z).2).1
      fun t ↦ (ContinuousLinearMap.snd ℝ Ec Eh).hasFDerivAt.comp_hasDerivAt t (hz t)
    ext t
    · exact (congrArg (fun w : ExpWeightedMap η Ec ↦ w t) hu_eq).symm
    · exact (congrArg (fun w : ExpWeightedMap η Eh ↦ w t) hv_eq).symm
  · intro hz t
    rw [hz]
    exact hasDerivAt_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
      (z 0).1 t

/-- **Time-shift invariance** of the fixed-point trajectory family:
`timeShift (hγ.trans hγη.le) σ (z_ξ^*) = z_{(z_ξ^* σ).1}^*`. -/
theorem timeShift_centerManifoldTrajectory (hAhPs : Commute Ah Ps) (ξ : Ec) (σ : ℝ) :
    ExpWeightedMap.timeShift (hγ.trans hγη.le) σ
        (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ) =
      centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
        ((centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ σ).1) := by
  set z := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ
  set zσ := ExpWeightedMap.timeShift (hγ.trans hγη.le) σ z
  have hzσ0 : (zσ 0).1 = (z σ).1 := by simp [zσ]
  rw [← hzσ0]
  refine (eq_centerManifoldTrajectory_iff Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hAhPs
    zσ).1 fun t ↦ ?_
  have hderiv := ((hasDerivAt_centerManifoldTrajectory
    Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ (t + σ)).scomp t
    ((hasDerivAt_id t).add_const σ)).congr_deriv (one_smul _ _)
  convert hderiv using 1
  · ext s <;> simp [z, zσ]
  · simp [z, zσ]

/-- **Global flow invariance**: every trajectory `z_ξ^*` stays inside `centerGraph h` for all
`t : ℝ`. -/
theorem centerManifoldTrajectory_mem_centerGraph (hAhPs : Commute Ah Ps) (ξ : Ec) (t : ℝ) :
    centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ t ∈
      centerGraph (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ) := by
  have hshift := congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w 0).2)
    (timeShift_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hAhPs ξ t)
  rw [ExpWeightedMap.timeShift_apply, zero_add] at hshift
  rw [mem_centerGraph_iff, centerManifoldGraph_def]
  exact hshift

/-- The center coordinate `t ↦ (z_ξ^* t).1` solves `reducedVectorField` induced by
`centerManifoldGraph`. -/
theorem hasDerivAt_centerManifoldTrajectory_fst (hAhPs : Commute Ah Ps) (ξ : Ec) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ s).1)
      (reducedVectorField Ac fc
        (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ)
        (centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ t).1) t :=
  isIntegralCurve_reducedVectorField_of_mem_centerGraph
    (hasDerivAt_centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ)
    (centerManifoldTrajectory_mem_centerGraph
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hAhPs ξ) t

/-- **Equilibrium pinning for trajectories**: when `fc 0 = 0` and `fh 0 = 0`, `z_0^* = 0`. -/
theorem centerManifoldTrajectory_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0) :
    centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ 0 = 0 := by
  refine (eq_centerManifoldTrajectory_of_isFixedPt
    Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ?_).symm
  ext t
  · simp only [lyapunovPerronOp_apply, ExpWeightedMap.zero_apply, Prod.fst_zero, map_zero,
      zero_add, hfc0]
    exact centerDuhamelIntegral_zero_left Ac t
  · simp only [lyapunovPerronOp_apply, ExpWeightedMap.zero_apply, Prod.snd_zero, hfh0]
    exact hyperbolicGreenIntegral_zero Ah Ps t

/-- **Equilibrium pinning for the center manifold graph**: when `fc 0 = 0` and `fh 0 = 0`,
`h 0 = 0`. -/
theorem centerManifoldGraph_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0) :
    centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ 0 = 0 := by
  rw [centerManifoldGraph_def,
    centerManifoldTrajectory_zero Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hfc0 hfh0]
  rfl

/-- **Origin tangency**: when `fc 0 = 0`, `fh 0 = 0`, and `HasFDerivAt fh 0 0`, the center
manifold graph map `h` is Fréchet differentiable at `0` with derivative `0`. -/
theorem hasFDerivAt_centerManifoldGraph_zero (hfc0 : fc 0 = 0) (hfh0 : fh 0 = 0)
    (hfh' : HasFDerivAt fh (0 : (Ec × Eh) →L[ℝ] Eh) 0) :
    HasFDerivAt
      (centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ)
      (0 : Ec →L[ℝ] Eh) 0 := by
  set h := centerManifoldGraph Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
  set z := centerManifoldTrajectory Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ
  set θ := max (Kc * (Lc : ℝ) / (η - γ)) (2 * Kh * (Lh : ℝ) / (α - η))
  set Cstar : ℝ := Kc / (1 - θ)
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ
  have hCstar_nonneg : 0 ≤ Cstar := div_nonneg hKc h1θ.le
  have hαη : 0 < α - η := sub_pos.2 hηα
  have hz0 : z 0 = 0 :=
    centerManifoldTrajectory_zero Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hfc0 hfh0
  have hh0 : h 0 = 0 :=
    centerManifoldGraph_zero Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ hfc0 hfh0
  have hz_bound (ξ : Ec) : ‖z ξ‖ ≤ Cstar * ‖ξ‖ := by
    have hle := norm_centerManifoldTrajectory_sub_le
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ 0
    change ‖z ξ - z 0‖ ≤ Cstar * ‖ξ - 0‖ at hle
    rwa [hz0, sub_zero, sub_zero] at hle
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  by_cases hC0 : Cstar = 0 ∨ Kh = 0
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    have hK0 : Kc = 0 ∨ Kh = 0 :=
      hC0.elim (fun h0 ↦ Or.inl ((div_eq_zero_iff.1 h0).resolve_right h1θ.ne')) Or.inr
    have hlip := norm_centerManifoldGraph_sub_le
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ 0
    change ‖h ξ - h 0‖ ≤ (2 * Kh * (Lh : ℝ) / (α - η)) * Cstar * ‖ξ - 0‖ at hlip
    rw [hh0, sub_zero, sub_zero] at hlip
    simp only [zero_add, hh0, sub_zero, zero_apply]
    rcases hK0 with rfl | rfl
    · have hCs0 : Cstar = 0 := by simp [Cstar]
      rw [hCs0, mul_zero, zero_mul] at hlip
      exact hlip.trans (mul_nonneg hε.le (norm_nonneg ξ))
    · simp only [mul_zero, zero_mul, zero_div] at hlip
      exact hlip.trans (mul_nonneg hε.le (norm_nonneg ξ))
  push Not at hC0
  have hCstar_pos : 0 < Cstar := lt_of_le_of_ne hCstar_nonneg (Ne.symm hC0.1)
  have hKh_pos : 0 < Kh := lt_of_le_of_ne hKh (Ne.symm hC0.2)
  have htail_lim : Tendsto (fun T : ℝ ↦
      2 * Kh * (Lh : ℝ) * Cstar / (α - η) * Real.exp (-(α - η) * T)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun T : ℝ ↦
        (2 * Kh * (Lh : ℝ) * Cstar / (α - η)) * Real.exp (-((α - η) * T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hαη)).const_mul
          (2 * Kh * (Lh : ℝ) * Cstar / (α - η))
    exact hcomp.congr fun T ↦ by rw [neg_mul]
  obtain ⟨T, hT_pos, hT_bound⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail_lim.eventually (Iio_mem_nhds (half_pos hε)))).exists
  set δ : ℝ := ε * (α - η) / (4 * Kh * Cstar)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨ρ, hρ_pos, hρ_bound⟩ := Metric.eventually_nhds_iff.1 <|
    Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hfh') hδ_pos
  set r : ℝ := ρ / (Cstar * Real.exp (η * T))
  refine Metric.eventually_nhds_iff.2 ⟨r, by positivity, fun ξ hξ ↦ ?_⟩
  rw [dist_zero_right] at hξ
  simp only [zero_add, hh0, sub_zero, zero_apply]
  have hfix := congrArg (fun w : ExpWeightedMap η (Ec × Eh) ↦ (w 0).2)
    (lyapunovPerronOp_centerManifoldTrajectory
      Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh hθ ξ)
  have hh_eq : h ξ = hyperbolicGreenIntegral Ah Ps (fun s ↦ fh (z ξ s)) 0 := by
    change h ξ = (lyapunovPerronOp Ac Ah Ps hKc hc hKh hs hu hγ hγη hηα hfc hfh ξ (z ξ) 0).2
    rw [hfix]; rfl
  rw [hh_eq, hyperbolicGreenIntegral_def]
  have hgz_bound (s : ℝ) : ‖fh (z ξ s)‖ ≤ ((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp (η * |s|) := by
    have hlip : ‖fh (z ξ s)‖ ≤ (Lh : ℝ) * ‖z ξ s‖ := by
      simpa [dist_eq_norm, hfh0] using hfh.dist_le_mul (z ξ s) 0
    calc ‖fh (z ξ s)‖ ≤ (Lh : ℝ) * (Real.exp (η * |s|) * ‖z ξ‖) :=
          hlip.trans (mul_le_mul_of_nonneg_left ((z ξ).norm_apply_le_exp_mul_norm s) Lh.coe_nonneg)
      _ ≤ (Lh : ℝ) * (Real.exp (η * |s|) * (Cstar * ‖ξ‖)) := by gcongr; exact hz_bound ξ
      _ = ((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp (η * |s|) := by ring
  have hcore_bound {s : ℝ} (hsT : |s| ≤ T) :
      ‖fh (z ξ s)‖ ≤ δ * Cstar * ‖ξ‖ * Real.exp (η * |s|) := by
    have hz_small : dist (z ξ s) 0 < ρ := by
      rw [dist_zero_right]
      calc ‖z ξ s‖ ≤ Real.exp (η * |s|) * ‖z ξ‖ := (z ξ).norm_apply_le_exp_mul_norm s
        _ ≤ Real.exp (η * T) * (Cstar * ‖ξ‖) := by gcongr; exacts [hγ.trans hγη.le, hz_bound ξ]
        _ < Real.exp (η * T) * (Cstar * r) := by gcongr
        _ = ρ := by
          dsimp only [r]
          field_simp [hCstar_pos.ne', (Real.exp_pos (η * T)).ne']
    have hfh_small := hρ_bound hz_small
    simp only [zero_add, hfh0, sub_zero, zero_apply] at hfh_small
    calc ‖fh (z ξ s)‖ ≤ δ * (Real.exp (η * |s|) * ‖z ξ‖) :=
          hfh_small.trans (mul_le_mul_of_nonneg_left ((z ξ).norm_apply_le_exp_mul_norm s) hδ_pos.le)
      _ ≤ δ * (Real.exp (η * |s|) * (Cstar * ‖ξ‖)) := by gcongr; exact hz_bound ξ
      _ = δ * Cstar * ‖ξ‖ * Real.exp (η * |s|) := by ring
  have hcont_fh : Continuous fun s ↦ fh (z ξ s) :=
    continuous_iff_continuousAt.2 fun s ↦ (hfh.continuous.continuousAt).comp
      ((map_continuous (z ξ)).continuousAt)
  have hIic_split :
      (∫ s in Iic (0 : ℝ), NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))) =
        (∫ s in Iic (-T), NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))) +
          ∫ s in Ioc (-T) 0, NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s))) := by
    have hint := integrableOn_hyperbolicGreen_stable hKh hs (hγ.trans hγη.le) hηα
      hcont_fh hgz_bound 0
    have hTle : -T ≤ 0 := by linarith
    rw [← Iic_union_Ioc_eq_Iic hTle, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (IntegrableOn.mono_set hint (Iic_subset_Iic.2 hTle))
      (IntegrableOn.mono_set hint Ioc_subset_Iic_self)]
  have hIoi_split :
      (∫ s in Ioi (0 : ℝ), NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))) =
        (∫ s in Ioc 0 T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))) +
          ∫ s in Ioi T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s))) := by
    have hint := integrableOn_hyperbolicGreen_unstable hKh hu (hγ.trans hγη.le) hηα
      hcont_fh hgz_bound 0
    rw [← Ioc_union_Ioi_eq_Ioi hT_pos.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (IntegrableOn.mono_set hint Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hint (Ioi_subset_Ioi hT_pos.le))]
  have hstable_tail :
      ‖∫ s in Iic (-T), NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖ ≤
        Kh * (Lh : ℝ) * Cstar * ‖ξ‖ / (α - η) * Real.exp (-(α - η) * T) := by
    have hbd := (integrableOn_exp_mul_Iic hαη (-T)).const_mul (Kh * ((Lh : ℝ) * Cstar * ‖ξ‖))
    refine (norm_integral_le_of_norm_le hbd <| (ae_restrict_mem measurableSet_Iic).mono
      fun s hs' ↦ ?_).trans_eq ?_
    · have hs0 : s ≤ 0 := hs'.trans (by linarith)
      calc ‖NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖
          ≤ Kh * Real.exp (-α * (0 - s)) * (((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp (η * |s|)) :=
            (hs (0 - s) (by linarith) _).trans
              (mul_le_mul_of_nonneg_left (hgz_bound s) (by positivity))
        _ = Kh * ((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp ((α - η) * s) := by
            rw [abs_of_nonpos hs0]
            have hexp : Real.exp (-α * (0 - s)) * Real.exp (η * -s) = Real.exp ((α - η) * s) := by
              rw [← Real.exp_add]; ring_nf
            linear_combination (Kh * ((Lh : ℝ) * Cstar * ‖ξ‖)) * hexp
    · rw [integral_const_mul, integral_exp_mul_Iic hαη (-T),
        show (α - η) * -T = -(α - η) * T by ring]; ring
  have hunstable_tail :
      ‖∫ s in Ioi T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖ ≤
        Kh * (Lh : ℝ) * Cstar * ‖ξ‖ / (α - η) * Real.exp (-(α - η) * T) := by
    have hbd := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hαη) T).const_mul
      (Kh * ((Lh : ℝ) * Cstar * ‖ξ‖))
    refine (norm_integral_le_of_norm_le hbd <| (ae_restrict_mem measurableSet_Ioi).mono
      fun s hs' ↦ ?_).trans_eq ?_
    · have hs0 : 0 ≤ s := hT_pos.le.trans hs'.le
      calc ‖NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖
          ≤ Kh * Real.exp (α * (0 - s)) * (((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp (η * |s|)) :=
            (hu (0 - s) (by linarith) _).trans
              (mul_le_mul_of_nonneg_left (hgz_bound s) (by positivity))
        _ = Kh * ((Lh : ℝ) * Cstar * ‖ξ‖) * Real.exp (-(α - η) * s) := by
            rw [abs_of_nonneg hs0]
            have hexp : Real.exp (α * (0 - s)) * Real.exp (η * s) = Real.exp (-(α - η) * s) := by
              rw [← Real.exp_add]; ring_nf
            linear_combination (Kh * ((Lh : ℝ) * Cstar * ‖ξ‖)) * hexp
    · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hαη) T, neg_div_neg_eq]; ring
  have hstable_core :
      ‖∫ s in Ioc (-T) 0, NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖ ≤
        Kh * δ * Cstar * ‖ξ‖ / (α - η) := by
    have hbd_all := (integrableOn_exp_mul_Iic hαη 0).const_mul (Kh * (δ * Cstar * ‖ξ‖))
    refine ((norm_integral_le_of_norm_le (IntegrableOn.mono_set hbd_all Ioc_subset_Iic_self) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs' ↦ ?_).trans
      (setIntegral_mono_set hbd_all (ae_of_all _ fun s ↦ by positivity)
        (Eventually.of_forall Ioc_subset_Iic_self))).trans_eq ?_
    · have habs : |s| ≤ T := abs_le.2 ⟨hs'.1.le, hs'.2.trans hT_pos.le⟩
      calc ‖NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖
          ≤ Kh * Real.exp (-α * (0 - s)) * (δ * Cstar * ‖ξ‖ * Real.exp (η * |s|)) :=
            (hs (0 - s) (by linarith [hs'.2]) _).trans
              (mul_le_mul_of_nonneg_left (hcore_bound habs) (by positivity))
        _ = Kh * (δ * Cstar * ‖ξ‖) * Real.exp ((α - η) * s) := by
            rw [abs_of_nonpos hs'.2]
            have hexp : Real.exp (-α * (0 - s)) * Real.exp (η * -s) = Real.exp ((α - η) * s) := by
              rw [← Real.exp_add]; ring_nf
            linear_combination (Kh * (δ * Cstar * ‖ξ‖)) * hexp
    · rw [integral_const_mul, integral_exp_mul_Iic hαη 0, mul_zero, Real.exp_zero]; ring
  have hunstable_core :
      ‖∫ s in Ioc 0 T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖ ≤
        Kh * δ * Cstar * ‖ξ‖ / (α - η) := by
    have hbd_all := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hαη) 0).const_mul
      (Kh * (δ * Cstar * ‖ξ‖))
    refine ((norm_integral_le_of_norm_le (IntegrableOn.mono_set hbd_all Ioc_subset_Ioi_self) <|
      (ae_restrict_mem measurableSet_Ioc).mono fun s hs' ↦ ?_).trans
      (setIntegral_mono_set hbd_all (ae_of_all _ fun s ↦ by positivity)
        (Eventually.of_forall Ioc_subset_Ioi_self))).trans_eq ?_
    · have habs : |s| ≤ T := abs_le.2 ⟨by linarith [hs'.1], hs'.2⟩
      calc ‖NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖
          ≤ Kh * Real.exp (α * (0 - s)) * (δ * Cstar * ‖ξ‖ * Real.exp (η * |s|)) :=
            (hu (0 - s) (by linarith [hs'.1]) _).trans
              (mul_le_mul_of_nonneg_left (hcore_bound habs) (by positivity))
        _ = Kh * (δ * Cstar * ‖ξ‖) * Real.exp (-(α - η) * s) := by
            rw [abs_of_nonneg hs'.1.le]
            have hexp : Real.exp (α * (0 - s)) * Real.exp (η * s) = Real.exp (-(α - η) * s) := by
              rw [← Real.exp_add]; ring_nf
            linear_combination (Kh * (δ * Cstar * ‖ξ‖)) * hexp
    · rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hαη) 0, mul_zero,
        Real.exp_zero, neg_div_neg_eq]; ring
  rw [hIic_split, hIoi_split]
  have hδ_eq : 2 * Kh * δ * Cstar / (α - η) = ε / 2 := by
    dsimp only [δ]; field_simp [hαη.ne', hKh_pos.ne', hCstar_pos.ne']; ring
  have hsum_bd :
      (‖∫ s in Iic (-T), NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖ +
        ‖∫ s in Ioc (-T) 0, NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖) +
      (‖∫ s in Ioc 0 T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖ +
        ‖∫ s in Ioi T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖) ≤
      (2 * Kh * (Lh : ℝ) * Cstar / (α - η) * Real.exp (-(α - η) * T)) * ‖ξ‖ +
        (2 * Kh * δ * Cstar / (α - η)) * ‖ξ‖ :=
    (add_le_add (add_le_add hstable_tail hstable_core)
      (add_le_add hunstable_core hunstable_tail)).trans_eq (by ring)
  have h2 : (2 * Kh * δ * Cstar / (α - η)) * ‖ξ‖ = (ε / 2) * ‖ξ‖ := by rw [hδ_eq]
  calc _ ≤ (‖∫ s in Iic (-T), NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖ +
            ‖∫ s in Ioc (-T) 0, NormedSpace.exp ((0 - s) • Ah) (Ps (fh (z ξ s)))‖) +
          (‖∫ s in Ioc 0 T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖ +
            ‖∫ s in Ioi T, NormedSpace.exp ((0 - s) • Ah) (fh (z ξ s) - Ps (fh (z ξ s)))‖) :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (2 * Kh * (Lh : ℝ) * Cstar / (α - η) * Real.exp (-(α - η) * T)) * ‖ξ‖ +
          (2 * Kh * δ * Cstar / (α - η)) * ‖ξ‖ := hsum_bd
    _ ≤ (ε / 2) * ‖ξ‖ + (ε / 2) * ‖ξ‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hT_bound.le (norm_nonneg _)) h2.le
    _ = ε * ‖ξ‖ := by ring

end FixedPointFamily

end LyapunovPerron

end Dynamics
