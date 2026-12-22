module

public import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
public import PaperLib.Analysis.SemilinearEllipticSplitting.ProfileSplitting
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak Compactness and Brezis--Lieb Splitting

Hilbert norm splitting on `H₀¹(Ω)` and `H¹(ℝ^N)`, local strong `L²` convergence and diagonal a.e.
convergence subsequences, weak nullity of receding translations, and the Brezis--Lieb lemma plus
Nemytskii derivative splitting for `|u|^{p-2} u`.

## Main declarations

* `TauCeti.tendsto_toWeakSpace_translateUniv_zero`,
  `TauCeti.tendsto_setIntegral_sq_sub_zero_of_weak`, `TauCeti.exists_subseq_ae_tendsto_of_weak`:
  receding translations, local Rellich convergence, and a.e. subsequences.
* `TauCeti.brezisLieb_tendsto`, `TauCeti.nemytskii_integrable_and_bound`,
  `TauCeti.nemytskii_splitting_dual`, `TauCeti.nemytskii_weak_tendsto`: Brezis--Lieb and
  Nemytskii derivative splitting.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Weak compactness, Hilbert splitting, and local Rellich convergence -/

section WeakCompactness

/-- Weak convergence in a real inner product space implies convergence of inner products. -/
theorem tendsto_inner_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} {u₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀))) (v : H) :
    Tendsto (fun n ↦ ⟪u n, v⟫_ℝ) atTop (𝓝 ⟪u₀, v⟫_ℝ) := by
  have h := (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ v)
  simpa only [innerSL_apply_apply, real_inner_comm] using h

/-- Hilbert norm splitting: if `u_n ⇀ u₀`, then `‖u_n‖² - ‖u_n - u₀‖² → ‖u₀‖²`. -/
theorem tendsto_norm_sq_sub_of_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} {u₀ : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₀))) :
    Tendsto (fun n ↦ ‖u n‖ ^ 2 - ‖u n - u₀‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := by
  have hinner := tendsto_inner_of_weak hw u₀
  have heq : (fun n ↦ ‖u n‖ ^ 2 - ‖u n - u₀‖ ^ 2) = fun n ↦ 2 * ⟪u n, u₀⟫_ℝ - ‖u₀‖ ^ 2 := by
    funext n
    rw [norm_sub_sq_real]
    ring
  rw [heq]
  have hlim : Tendsto (fun n ↦ 2 * ⟪u n, u₀⟫_ℝ - ‖u₀‖ ^ 2) atTop (𝓝 (2 * ⟪u₀, u₀⟫_ℝ - ‖u₀‖ ^ 2)) :=
    (hinner.const_mul 2).sub tendsto_const_nhds
  rwa [real_inner_self_eq_norm_sq, show 2 * ‖u₀‖ ^ 2 - ‖u₀‖ ^ 2 = ‖u₀‖ ^ 2 by ring] at hlim

/-- Weak convergence in `H₀¹(Ω)` implies `L²`-value norm-squared splitting. -/
theorem tendsto_value_norm_sq_sub_of_weak {N : ℕ} {Omega : Opens ℝ^[N]} {u : ℕ → H₀¹(Omega)}
    {u₀ : H₀¹(Omega)}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀))) :
    Tendsto (fun n ↦ ‖W1p.value (u n : H¹(Omega))‖ ^ 2 -
        ‖W1p.value ((u n - u₀ : H₀¹(Omega)) : H¹(Omega))‖ ^ 2) atTop
      (𝓝 (‖W1p.value (u₀ : H¹(Omega))‖ ^ 2)) := by
  have hwv := (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).tendsto_toWeakSpace_comp hw
  simpa only [W1p0.valueL_apply, Submodule.coe_sub, map_sub] using
    tendsto_norm_sq_sub_of_weak hwv

/-- Weak convergence in `H₀¹(Ω)` implies `L²`-gradient norm-squared splitting. -/
theorem tendsto_gradient_norm_sq_sub_of_weak {N : ℕ} {Omega : Opens ℝ^[N]} {u : ℕ → H₀¹(Omega)}
    {u₀ : H₀¹(Omega)}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀))) :
    Tendsto (fun n ↦ ‖W1p.gradient (u n : H¹(Omega))‖ ^ 2 -
        ‖W1p.gradient ((u n - u₀ : H₀¹(Omega)) : H¹(Omega))‖ ^ 2) atTop
      (𝓝 (‖W1p.gradient (u₀ : H¹(Omega))‖ ^ 2)) := by
  let G : H₀¹(Omega) →L[ℝ] Lp ℝ^[N] 2 (volume.restrict (Omega : Set ℝ^[N])) :=
    (W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).comp
      (w1p0Submodule volume Omega 2).toSubmodule.subtypeL
  have hwg := G.tendsto_toWeakSpace_comp hw
  simpa only [G, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Submodule.coe_sub, map_sub] using tendsto_norm_sq_sub_of_weak hwg

/-- Weak convergence in `H₀¹(Ω)` implies inner-product convergence for values and gradients. -/
theorem tendsto_value_and_gradient_inner_of_weak {N : ℕ} {Omega : Opens ℝ^[N]} {u : ℕ → H₀¹(Omega)}
    {u₀ : H₀¹(Omega)}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(Omega) (u n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(Omega) u₀))) (v : H₀¹(Omega)) :
    Tendsto (fun n ↦ ⟪W1p.value (u n : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ) atTop
      (𝓝 ⟪W1p.value (u₀ : H¹(Omega)), W1p.value (v : H¹(Omega))⟫_ℝ) ∧
    Tendsto (fun n ↦ ⟪W1p.gradient (u n : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ) atTop
      (𝓝 ⟪W1p.gradient (u₀ : H¹(Omega)), W1p.gradient (v : H¹(Omega))⟫_ℝ) := by
  refine ⟨?_, ?_⟩
  · have hwv := (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).tendsto_toWeakSpace_comp hw
    simpa only [W1p0.valueL_apply] using tendsto_inner_of_weak hwv (W1p.value (v : H¹(Omega)))
  · let G : H₀¹(Omega) →L[ℝ] Lp ℝ^[N] 2 (volume.restrict (Omega : Set ℝ^[N])) :=
      (W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).comp
        (w1p0Submodule volume Omega 2).toSubmodule.subtypeL
    have hwg := G.tendsto_toWeakSpace_comp hw
    simpa only [G, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using
      tendsto_inner_of_weak hwg (W1p.gradient (v : H¹(Omega)))

/-- Local Rellich compactness: weak convergence `f_n ⇀ f₀` in `H¹(ℝ^N)` yields strong `L²`
convergence on every ball `ball 0 R`. -/
theorem tendsto_setIntegral_sq_sub_zero_of_weak {N : ℕ} {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) f₀))) (R : ℝ) :
    Tendsto (fun n ↦ ∫ x in ball (0 : ℝ^[N]) R,
      (W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2) atTop (𝓝 0) := by
  let R' : ℝ := max R 1
  let B : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R', isOpen_ball⟩
  have hBc : IsCompact (closure (B : Set ℝ^[N])) :=
    (isCompact_closedBall (0 : ℝ^[N]) R').of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hBtop : closure (B : Set ℝ^[N]) ⊆ (⊤Ω[N] : Set ℝ^[N]) := subset_univ _
  let K : H₀¹(⊤Ω[N]) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set ℝ^[N])) :=
    ((W1p.value (mu := volume) (Omega := B) (p := 2)).comp
      (W1p.restrictL (le_top : B ≤ ⊤Ω[N]))).comp
      (w1p0Submodule volume ⊤Ω[N] 2).toSubmodule.subtypeL
  have hK : IsCompactOperator K :=
    (W1p.isCompactOperator_value_restrictL (mu := volume) (Omega := ⊤Ω[N]) (V := B) (p := 2)
      hBc hBtop).comp_clm _
  have hstrong : Tendsto (fun n ↦ K (f n)) atTop (𝓝 (K f₀)) :=
    ContinuousLinearMap.isDunfordPettis_def.mp hK.isDunfordPettis hw
  have hnorm_sq : Tendsto (fun n ↦ ‖K (f n) - K f₀‖ ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖K (f n) - K f₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        (continuous_norm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hstrong)
    simpa only [zero_pow two_ne_zero] using h0.pow 2
  refine squeeze_zero (fun n ↦ setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    (fun n ↦ ?_) hnorm_sq
  have hsub : ball (0 : ℝ^[N]) R ⊆ (B : Set ℝ^[N]) := ball_subset_ball (le_max_left R 1)
  have hKn : ∀ u : H₀¹(⊤Ω[N]),
      K u = W1p.value (W1p.restrictL (le_top : B ≤ ⊤Ω[N]) (u : H¹(⊤Ω[N]))) :=
    fun _ ↦ rfl
  have hKeq :
      (K (f n) - K f₀ : Lp ℝ 2 (volume.restrict (B : Set ℝ^[N]))) =ᵐ[volume.restrict
        (B : Set ℝ^[N])]
      fun x ↦ W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x := by
    filter_upwards [Lp.coeFn_sub (K (f n)) (K f₀),
      W1p.value_restrictL_ae (le_top : B ≤ ⊤Ω[N]) (f n : H¹(⊤Ω[N])),
      W1p.value_restrictL_ae (le_top : B ≤ ⊤Ω[N]) (f₀ : H¹(⊤Ω[N]))] with x h1 h2 h3
    have ha : (K (f n) : ℝ^[N] → ℝ) x = W1p.value (f n : H¹(⊤Ω[N])) x :=
      (congrArg (fun g : Lp ℝ 2 (volume.restrict (B : Set ℝ^[N])) ↦ g x) (hKn (f n))).trans h2
    have hb : (K f₀ : ℝ^[N] → ℝ) x = W1p.value (f₀ : H¹(⊤Ω[N])) x :=
      (congrArg (fun g : Lp ℝ 2 (volume.restrict (B : Set ℝ^[N])) ↦ g x) (hKn f₀)).trans h3
    exact h1.trans (congrArg₂ (· - ·) ha hb)
  have hintB : IntegrableOn (fun x ↦ (W1p.value (f n : H¹(⊤Ω[N])) x -
      W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2) (B : Set ℝ^[N]) volume := by
    have hsq := (Lp.memLp (K (f n) - K f₀)).integrable_sq
    refine hsq.congr (hKeq.mono fun x hx ↦ ?_)
    exact congrArg (· ^ 2) hx
  have hnormB : ‖K (f n) - K f₀‖ ^ 2 = ∫ x in (B : Set ℝ^[N]),
      (W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (hKeq.mono fun x hx ↦ ?_)
    exact (congrArg₂ (inner ℝ) hx hx).trans
      (by dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  rw [hnormB]
  exact setIntegral_mono_set hintB (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hx ↦ hsub hx)

/-- Every weakly convergent sequence in `H¹(ℝ^N)` admits a subsequence converging pointwise
almost everywhere on `ℝ^N`. -/
theorem exists_subseq_ae_tendsto_of_weak {N : ℕ} {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) f₀))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f (φ n) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x)) := by
  have hstep : ∀ m k : ℕ, ∃ n : ℕ, k < n ∧
      (∫ x in ball (0 : ℝ^[N]) ((m : ℝ) + 1),
        (W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2) <
        (1 / 4 : ℝ) ^ m := by
    intro m k
    have ht := Metric.tendsto_atTop.mp (tendsto_setIntegral_sq_sub_zero_of_weak hw ((m : ℝ) + 1))
      ((1 / 4 : ℝ) ^ m) (by positivity)
    obtain ⟨N₀, hN₀⟩ := ht
    refine ⟨max N₀ (k + 1), by omega, ?_⟩
    have hnn : 0 ≤ ∫ x in ball (0 : ℝ^[N]) ((m : ℝ) + 1),
        (W1p.value (f (max N₀ (k + 1)) : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2 :=
      setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₀ (max N₀ (k + 1)) (le_max_left _ _)
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose (fun m prev ↦ (hstep (m + 1) prev).choose)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ (hstep (m + 1) (φ m)).choose_spec.1
  have hφ_bd : ∀ m : ℕ, (∫ x in ball (0 : ℝ^[N]) ((m : ℝ) + 1),
      (W1p.value (f (φ m) : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2) <
      (1 / 4 : ℝ) ^ m := by
    intro m
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2
    | succ m => exact (hstep (m + 1) (φ m)).choose_spec.2
  refine ⟨φ, hφ_mono, ?_⟩
  have hball : ∀ R : ℕ, ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1)),
      Tendsto (fun n ↦ W1p.value (f (φ n) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x)) := by
    intro R
    let g : ℕ → ℝ^[N] → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal ((W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2)
    have hgm : ∀ m, AEMeasurable (g m) (volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1))) := by
      intro m
      have h1 : AEStronglyMeasurable (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])))
          (volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1))) :=
        (Lp.aestronglyMeasurable (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])))).mono_measure
          (by simp only [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
      have h2 : AEStronglyMeasurable (W1p.value (f₀ : H¹(⊤Ω[N])))
          (volume.restrict (ball (0 : ℝ^[N]) ((R : ℝ) + 1))) :=
        (Lp.aestronglyMeasurable (W1p.value (f₀ : H¹(⊤Ω[N])))).mono_measure
          (by simp only [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
      exact (((h1.sub h2).pow 2).aemeasurable).ennreal_ofReal
    have hsum_fin : (∫⁻ x in ball (0 : ℝ^[N]) ((R : ℝ) + 1), ∑' m, g m x) ≠ ∞ := by
      rw [lintegral_tsum hgm]
      have hle : ∀ m : ℕ, (∫⁻ x in ball (0 : ℝ^[N]) ((R : ℝ) + 1), g m x) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ m) := by
        intro m
        have hsub : ball (0 : ℝ^[N]) ((R : ℝ) + 1) ⊆ ball (0 : ℝ^[N]) (((m + R : ℕ) : ℝ) + 1) :=
          ball_subset_ball (by push_cast; linarith)
        have hint : IntegrableOn (fun x ↦ (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x -
            W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2)
            (ball (0 : ℝ^[N]) (((m + R : ℕ) : ℝ) + 1)) volume := by
          have hf1 := Lp.memLp (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])))
          have hf0 := Lp.memLp (W1p.value (f₀ : H¹(⊤Ω[N])))
          simp only [Opens.coe_top, Measure.restrict_univ] at hf1 hf0
          simpa only [Pi.sub_apply] using ((hf1.sub hf0).integrable_sq).integrableOn
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hmono := setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ hx ↦ hsub hx)
        have hpow : (1 / 4 : ℝ) ^ (m + R) ≤ (1 / 4 : ℝ) ^ m := by
          rw [pow_add]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        exact hmono.trans ((hφ_bd (m + R)).le.trans hpow)
      have hgeom : (∑' m : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ m)) < ∞ := by
        have heq : (fun m : ℕ ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ m)) =
            fun m : ℕ ↦ (ENNReal.ofReal (1 / 4 : ℝ)) ^ m := by
          funext m; rw [ENNReal.ofReal_pow (by norm_num)]
        rw [heq, ENNReal.tsum_geometric]
        have hlt : ENNReal.ofReal (1 / 4 : ℝ) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
        exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hlt)
      exact ((tsum_le_tsum hle).trans_lt hgeom).ne
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hgm) hsum_fin] with x hx
    have hzero : Tendsto (fun m ↦ g m x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    have hsq_zero : Tendsto (fun m ↦ (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x -
        W1p.value (f₀ : H¹(⊤Ω[N])) x) ^ 2) atTop (𝓝 0) := by
      have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hzero
      simp only [Function.comp_def, ENNReal.toReal_zero, g] at hto
      exact hto.congr fun m ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    have hdiff_zero : Tendsto (fun m ↦ W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x -
        W1p.value (f₀ : H¹(⊤Ω[N])) x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hsq_zero ⊢
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨M₀, fun m hm ↦ ?_⟩
      have h1 := hM₀ m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
      rw [Real.dist_eq, sub_zero]
      nlinarith [sq_abs (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x),
        abs_nonneg (W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x)]
    have hshift : Tendsto (fun m ↦ W1p.value (f (φ (m + R)) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x)) := tendsto_sub_nhds_zero_iff.mp hdiff_zero
    exact (tendsto_add_atTop_iff_nat R).mp hshift
  have hall : ∀ᵐ x ∂volume, ∀ R : ℕ, x ∈ ball (0 : ℝ^[N]) ((R : ℝ) + 1) →
      Tendsto (fun n ↦ W1p.value (f (φ n) : H¹(⊤Ω[N])) x) atTop
        (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x)) := by
    rw [ae_all_iff]
    intro R
    exact (ae_restrict_iff' isOpen_ball.measurableSet).mp (hball R)
  filter_upwards [hall] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact hx R (by rw [mem_ball_zero_iff]; linarith)

private lemma inner_eq_value_add_gradient {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    ⟪u, v⟫_ℝ = ⟪W1p.value (u : H¹(⊤Ω[N])), W1p.value (v : H¹(⊤Ω[N]))⟫_ℝ +
      ⟪W1p.gradient (u : H¹(⊤Ω[N])), W1p.gradient (v : H¹(⊤Ω[N]))⟫_ℝ := by
  have h1 := norm_add_sq_real u v
  have h2 := norm_add_sq_real (W1p.value (u : H¹(⊤Ω[N]))) (W1p.value (v : H¹(⊤Ω[N])))
  have h3 := norm_add_sq_real (W1p.gradient (u : H¹(⊤Ω[N]))) (W1p.gradient (v : H¹(⊤Ω[N])))
  have hu := W1p0.norm_sq_eq u
  have hv := W1p0.norm_sq_eq v
  have huv : ‖u + v‖ ^ 2 = ‖W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N]))‖ ^ 2 +
      ‖W1p.gradient (u : H¹(⊤Ω[N])) + W1p.gradient (v : H¹(⊤Ω[N]))‖ ^ 2 := by
    have h := W1p0.norm_sq_eq (u + v)
    have hv_eq : W1p.value ((u + v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
        W1p.value (u : H¹(⊤Ω[N])) + W1p.value (v : H¹(⊤Ω[N])) :=
      (congrArg W1p.value (Submodule.coe_add u v)).trans (map_add W1p.value _ _)
    have hg_eq : W1p.gradient ((u + v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) =
        W1p.gradient (u : H¹(⊤Ω[N])) + W1p.gradient (v : H¹(⊤Ω[N])) :=
      (congrArg W1p.gradient (Submodule.coe_add u v)).trans (map_add W1p.gradient _ _)
    exact h.trans (congrArg₂ (fun a b ↦ ‖a‖ ^ 2 + ‖b‖ ^ 2) hv_eq hg_eq)
  linarith

private def testFuncToH1 {N : ℕ} (φ : 𝓓(⊤Ω[N], ℝ)) : H₀¹(⊤Ω[N]) :=
  ⟨W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := 2) φ⟩

private lemma inner_testFunction_translateUniv_eq_zero {N : ℕ} (φ ψ : 𝓓(⊤Ω[N], ℝ))
    {R : ℝ} (hR₁ : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R)
    (hR₂ : tsupport (ψ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R) {z : ℝ^[N]} (hz : 2 * R < ‖z‖) :
    ⟪testFuncToH1 ψ, W1p0.translateUniv z (testFuncToH1 φ)⟫_ℝ = 0 := by
  have hdisj : ∀ x : ℝ^[N], x ∈ tsupport (ψ : ℝ^[N] → ℝ) → x - z ∉ tsupport (φ : ℝ^[N] → ℝ) := by
    intro x hx hmem
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hR₂ hx)
    have hxzR : ‖x - z‖ < R := mem_ball_zero_iff.mp (hR₁ hmem)
    have htri := norm_sub_norm_le z x
    rw [norm_sub_rev] at htri
    linarith
  have hval0 : (fun x ↦ ⟪W1p.value (testFuncToH1 ψ : H¹(⊤Ω[N])) x,
      W1p.value (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume] 0 := by
    have htr := (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp
      (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
    filter_upwards [W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ,
      W1p0.value_translateUniv_ae z (testFuncToH1 φ), htr] with x h1 h2 h3
    have heq : ⟪W1p.value (testFuncToH1 ψ : H¹(⊤Ω[N])) x,
        W1p.value (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])) x⟫_ℝ =
        ⟪(ψ : ℝ^[N] → ℝ) x, (φ : ℝ^[N] → ℝ) (x - z)⟫_ℝ :=
      congrArg₂ (inner ℝ) h1 (h2.trans h3)
    refine heq.trans ?_
    by_cases hx : x ∈ tsupport (ψ : ℝ^[N] → ℝ)
    · rw [image_eq_zero_of_notMem_tsupport (hdisj x hx), inner_zero_right]; rfl
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]; rfl
  have hgrad0 : (fun x ↦ ⟪W1p.gradient (testFuncToH1 ψ : H¹(⊤Ω[N])) x,
      W1p.gradient (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])) x⟫_ℝ) =ᵐ[volume] 0 := by
    have htr := (measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp
      (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
    filter_upwards [W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ,
      W1p0.gradient_translateUniv_ae z (testFuncToH1 φ), htr] with x h1 h2 h3
    have heq : ⟪W1p.gradient (testFuncToH1 ψ : H¹(⊤Ω[N])) x,
        W1p.gradient (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])) x⟫_ℝ =
        ⟪_root_.gradient (ψ : ℝ^[N] → ℝ) x, _root_.gradient (φ : ℝ^[N] → ℝ) (x - z)⟫_ℝ :=
      congrArg₂ (inner ℝ) h1 (h2.trans h3)
    refine heq.trans ?_
    by_cases hx : x ∈ tsupport (ψ : ℝ^[N] → ℝ)
    · have hg0 : _root_.gradient (φ : ℝ^[N] → ℝ) (x - z) = 0 :=
        ((notMem_tsupport_iff_eventuallyEq.mp (hdisj x hx)).gradient_eq).trans
          (gradient_fun_const (x - z) 0)
      rw [hg0, inner_zero_right]; rfl
    · have hg0 : _root_.gradient (ψ : ℝ^[N] → ℝ) x = 0 :=
        ((notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq).trans (gradient_fun_const x 0)
      rw [hg0, inner_zero_left]; rfl
  have hv_eq : ⟪W1p.value (testFuncToH1 ψ : H¹(⊤Ω[N])),
      W1p.value (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N]))⟫_ℝ = 0 := by
    have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) (W1p.value (testFuncToH1 ψ : H¹(⊤Ω[N])))
      (W1p.value (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])))
    simp only [Opens.coe_top, setIntegral_univ] at h
    exact h.trans ((integral_congr_ae hval0).trans (by rw [Pi.zero_def, integral_zero]))
  have hg_eq : ⟪W1p.gradient (testFuncToH1 ψ : H¹(⊤Ω[N])),
      W1p.gradient (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N]))⟫_ℝ = 0 := by
    have h := MeasureTheory.L2.inner_def (𝕜 := ℝ) (W1p.gradient (testFuncToH1 ψ : H¹(⊤Ω[N])))
      (W1p.gradient (W1p0.translateUniv z (testFuncToH1 φ) : H¹(⊤Ω[N])))
    simp only [Opens.coe_top, setIntegral_univ] at h
    exact h.trans ((integral_congr_ae hgrad0).trans (by rw [Pi.zero_def, integral_zero]))
  exact (inner_eq_value_add_gradient (testFuncToH1 ψ)
    (W1p0.translateUniv z (testFuncToH1 φ))).trans (by rw [hv_eq, hg_eq, add_zero])

private lemma abs_inner_map_lt_of_approx {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : H ≃ₗᵢ[ℝ] H) {v vψ w wφ : H} {η ε : ℝ} (hε : 0 < ε)
    (hη_le1 : η ≤ 1) (hη_le : η ≤ ε / (2 * (‖v‖ + ‖w‖ + 2)))
    (hvψ : ‖v - vψ‖ < η) (hwφ : ‖w - wφ‖ < η) (h0 : ⟪vψ, T wφ⟫_ℝ = 0) :
    |⟪v, T w⟫_ℝ| < ε := by
  have hsplit : ⟪v, T w⟫_ℝ = ⟪v - vψ, T w⟫_ℝ + ⟪vψ, T (w - wφ)⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, h0]; ring
  have h1 : |⟪v - vψ, T w⟫_ℝ| ≤ ‖v - vψ‖ * ‖w‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm (v - vψ) (T w)
  have h2 : |⟪vψ, T (w - wφ)⟫_ℝ| ≤ ‖vψ‖ * ‖w - wφ‖ := by
    simpa only [LinearIsometryEquiv.norm_map] using abs_real_inner_le_norm vψ (T (w - wφ))
  have hvψ_norm : ‖vψ‖ ≤ ‖v‖ + 1 := by
    have htri : ‖vψ‖ - ‖v‖ ≤ ‖v - vψ‖ := (norm_sub_norm_le vψ v).trans_eq (norm_sub_rev vψ v)
    linarith
  have hdenom : 0 < ‖v‖ + ‖w‖ + 2 := by positivity
  rw [hsplit]
  calc |⟪v - vψ, T w⟫_ℝ + ⟪vψ, T (w - wφ)⟫_ℝ|
      ≤ ‖v - vψ‖ * ‖w‖ + ‖vψ‖ * ‖w - wφ‖ := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ η * ‖w‖ + (‖v‖ + 1) * η :=
        add_le_add (mul_le_mul_of_nonneg_right hvψ.le (norm_nonneg w))
          (mul_le_mul hvψ_norm hwφ.le (norm_nonneg _) (by positivity))
    _ = η * (‖v‖ + ‖w‖ + 1) := by ring
    _ ≤ (ε / (2 * (‖v‖ + ‖w‖ + 2))) * (‖v‖ + ‖w‖ + 1) :=
        mul_le_mul_of_nonneg_right hη_le (by positivity)
    _ < ε := by
        have : (ε / (2 * (‖v‖ + ‖w‖ + 2))) * (‖v‖ + ‖w‖ + 1) =
            (ε / 2) * ((‖v‖ + ‖w‖ + 1) / (‖v‖ + ‖w‖ + 2)) := by
          field_simp [hdenom.ne']
        rw [this]
        have hfrac : (‖v‖ + ‖w‖ + 1) / (‖v‖ + ‖w‖ + 2) < 1 :=
          (div_lt_one hdenom).mpr (by linarith)
        nlinarith

private lemma dist_testFuncToH1_eq {N : ℕ} (u : H₀¹(⊤Ω[N])) (φ : 𝓓(⊤Ω[N], ℝ)) :
    ‖u - testFuncToH1 φ‖ = dist (u : H¹(⊤Ω[N])) (W1p.ofTestFunctionₗ volume ⊤Ω[N] 2 φ) := by
  rw [← Submodule.norm_coe, Submodule.coe_sub, ← dist_eq_norm]
  rfl

private lemma exists_testFuncToH1_approx {N : ℕ} (u : H₀¹(⊤Ω[N])) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : 𝓓(⊤Ω[N], ℝ), ‖u - testFuncToH1 φ‖ < δ := by
  have hdense := W1p.denseRange_ofTestFunctionₗ_top (E := ℝ^[N]) (mu := volume) (p := 2)
    (by norm_num)
  obtain ⟨φ, hφ⟩ := Metric.mem_closure_range_iff.mp (hdense (u : H¹(⊤Ω[N]))) δ hδ
  exact ⟨φ, (dist_testFuncToH1_eq u φ).trans_lt hφ⟩

private lemma tendsto_toWeakSpace_zero_of_forall_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {x : ℕ → H}
    (h : ∀ v : H, Tendsto (fun n ↦ ⟪v, x n⟫_ℝ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  simp only [map_zero]
  simpa only [InnerProductSpace.toDual_apply_apply] using h v

private lemma tendsto_inner_translateUniv_zero {N : ℕ} (w v : H₀¹(⊤Ω[N])) {z : ℕ → ℝ^[N]}
    (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop) :
    Tendsto (fun n ↦ ⟪v, W1p0.translateUniv (z n) w⟫_ℝ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min 1 (ε / (2 * (‖v‖ + ‖w‖ + 2)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  refine (exists_testFuncToH1_approx w hη).elim fun φ hwφ ↦
    (exists_testFuncToH1_approx v hη).elim fun ψ hvψ ↦
    (φ.hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])).elim fun R₁ hR₁ ↦
    (ψ.hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])).elim fun R₂ hR₂ ↦ ?_
  let R : ℝ := max R₁ R₂ + 1
  have hR₁' : tsupport (φ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R :=
    hR₁.trans (ball_subset_ball (by dsimp [R]; linarith [le_max_left R₁ R₂]))
  have hR₂' : tsupport (ψ : ℝ^[N] → ℝ) ⊆ ball (0 : ℝ^[N]) R :=
    hR₂.trans (ball_subset_ball (by dsimp [R]; linarith [le_max_right R₁ R₂]))
  refine (eventually_atTop.mp (hz.eventually_gt_atTop (2 * R))).elim fun N₀ hN₀ ↦
    ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact abs_inner_map_lt_of_approx (H := H₀¹(⊤Ω[N])) (W1p0.translateUniv (z n)) hε
    (min_le_left _ _) (min_le_right _ _) hvψ hwφ
    (inner_testFunction_translateUniv_eq_zero φ ψ hR₁' hR₂' (hN₀ n hn))

/-- Receding translations converge weakly to zero in `H¹(ℝ^N)`. -/
theorem tendsto_toWeakSpace_translateUniv_zero {N : ℕ} (w : H₀¹(⊤Ω[N])) {z : ℕ → ℝ^[N]}
    (hz : Tendsto (fun n ↦ ‖z n‖) atTop atTop) :
    Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (W1p0.translateUniv (z n) w)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) 0)) :=
  tendsto_toWeakSpace_zero_of_forall_inner fun v ↦ tendsto_inner_translateUniv_zero w v hz

end WeakCompactness

/-! ### Abstract dominated convergence and elementary power inequalities -/

section ElementaryInequalities

/-- Abstract Brezis--Lieb dominated convergence criterion: if `0 ≤ W_n ≤ ε A_n + C_ε B` a.e. for
every `ε > 0`, `∫ A_n ≤ M`, `B ∈ L¹`, and `W_n → 0` a.e., then `∫ W_n → 0`. -/
theorem tendsto_integral_zero_of_ae_of_le_eps_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {W A : ℕ → α → ℝ} {B : α → ℝ} {M : ℝ}
    (hW_int : ∀ n, Integrable (W n) μ) (hW_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ W n x)
    (hA_int : ∀ n, Integrable (A n) μ) (hA_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ A n x)
    (hA_bdd : ∀ n, ∫ x, A n x ∂μ ≤ M)
    (hB_int : Integrable B μ) (hB_nn : ∀ᵐ x ∂μ, 0 ≤ B x)
    (hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0))
    (hdom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, ∀ᵐ x ∂μ, W n x ≤ ε * A n x + C * B x) :
    Tendsto (fun n ↦ ∫ x, W n x ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let M' : ℝ := max M 0 + 1
  have hM' : 0 < M' := by dsimp [M']; positivity
  let ε : ℝ := δ / (2 * M')
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hdom ε hε
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let H : ℕ → α → ℝ := fun n x ↦ max (W n x - ε * A n x) 0
  have hH_int : ∀ n, Integrable (H n) μ := fun n ↦
    ((hW_int n).sub ((hA_int n).const_mul ε)).sup (integrable_zero _ _ _)
  have hH_bound : ∀ n, ∀ᵐ x ∂μ, ‖H n x‖ ≤ C' * B x := by
    intro n
    filter_upwards [hC n, hB_nn] with x hx hBx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [le_max_left C 0]) (mul_nonneg hC' hBx)
  have hH_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ H n x) atTop (𝓝 0) := by
    filter_upwards [hW_ae, ae_all_iff.mpr hW_nn, ae_all_iff.mpr hA_nn] with x hxW hxWnn hxA
    refine squeeze_zero (fun n ↦ le_max_right _ _) (fun n ↦ ?_) hxW
    exact max_le (by linarith [mul_nonneg hε.le (hxA n)]) (hxWnn n)
  have hH_lim : Tendsto (fun n ↦ ∫ x, H n x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun x ↦ C' * B x)
        (fun n ↦ (hH_int n).aestronglyMeasurable) (hB_int.const_mul C') hH_bound hH_ae
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hH_lim (δ / 2) (half_pos hδ)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hW_int_nn : 0 ≤ ∫ x, W n x ∂μ := integral_nonneg_of_ae (hW_nn n)
  have hH_int_nn : 0 ≤ ∫ x, H n x ∂μ :=
    integral_nonneg_of_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
  have hle : ∫ x, W n x ∂μ ≤ (∫ x, H n x ∂μ) + ε * ∫ x, A n x ∂μ := by
    rw [← integral_const_mul, ← integral_add (hH_int n) ((hA_int n).const_mul ε)]
    exact integral_mono_ae (hW_int n) ((hH_int n).add ((hA_int n).const_mul ε))
      (Eventually.of_forall fun x ↦ by dsimp [H]; linarith [le_max_left (W n x - ε * A n x) 0])
  have hH_lt : ∫ x, H n x ∂μ < δ / 2 := by
    have := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hH_int_nn] at this
  have hA_lt : ε * ∫ x, A n x ∂μ < δ / 2 := by
    have hMlt : ∫ x, A n x ∂μ < M' :=
      (hA_bdd n).trans_lt (by dsimp [M']; linarith [le_max_left M 0])
    have heq : ε * M' = δ / 2 := by dsimp [ε]; field_simp [hM'.ne']
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hW_int_nn]
  linarith

private lemma abs_rpow_sub_rpow_le {q : ℝ} (hq : 1 < q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ q - y ^ q| ≤ q * max x y ^ (q - 1) * |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y, max_comm]
    exact this hy hx (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc x y) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hderiv : ∀ t ∈ Ioo x y, HasDerivAt (fun s : ℝ ↦ s ^ q) (q * t ^ (q - 1)) t :=
    fun t _ ↦ Real.hasDerivAt_rpow_const (Or.inr hq.le)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t ↦ q * t ^ (q - 1)) hlt hcont hderiv
  have hdiff : y ^ q - x ^ q = (q * c ^ (q - 1)) * (y - x) := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    exact ((eq_div_iff hne).mp hslope).symm
  rw [abs_sub_comm, abs_sub_comm x y, hdiff, abs_mul,
    abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hx.trans hc.1.le) _)),
    max_eq_right hxy]
  have hc_le : c ^ (q - 1) ≤ y ^ (q - 1) :=
    Real.rpow_le_rpow (hx.trans hc.1.le) hc.2.le (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by linarith)) (abs_nonneg _)

private lemma add_rpow_le_two_rpow {q : ℝ} (hq : 0 < q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ q ≤ 2 ^ q * (x ^ q + y ^ q) := by
  have hle : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ q ≤ (2 * max x y) ^ q := Real.rpow_le_rpow (by linarith) hle hq.le
    _ = 2 ^ q * max x y ^ q := Real.mul_rpow zero_le_two (le_max_of_le_left hx)
    _ ≤ 2 ^ q * (x ^ q + y ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
        rcases le_total x y with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx q]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy q]

private lemma brezisLieb_pointwise_bound {p : ℝ} (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, |(|a + b| ^ p - |a| ^ p - |b| ^ p)| ≤
      ε * |a| ^ p + C * |b| ^ p := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  let K : ℝ := p * 2 ^ (p - 1)
  have hK : 0 < K := by positivity
  let p' : ℝ := p / (p - 1)
  have hconj : p'.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div (by linarith)).mpr (by linarith), ?_⟩
    simp only [p', inv_div]
    field_simp [hp0.ne', (show p - 1 ≠ 0 by linarith)]
    ring
  let t : ℝ := (ε * p') ^ (1 / p')
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hconj.pos) _
  let C : ℝ := (K / t) ^ p / p + K + 1
  refine ⟨C, by positivity, fun a b ↦ ?_⟩
  have hmvt : |(|a + b| ^ p - |a| ^ p)| ≤ p * (|a| + |b|) ^ (p - 1) * |b| := by
    have h1 := abs_rpow_sub_rpow_le hp1 (abs_nonneg (a + b)) (abs_nonneg a)
    have hmax : max |a + b| |a| ≤ |a| + |b| :=
      max_le (abs_add_le a b) (by linarith [abs_nonneg b])
    have hdiff : |(|a + b| - |a|)| ≤ |b| := by
      simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (a + b) a
    calc |(|a + b| ^ p - |a| ^ p)|
        ≤ p * max |a + b| |a| ^ (p - 1) * |(|a + b| - |a|)| := h1
      _ ≤ p * (|a| + |b|) ^ (p - 1) * |b| :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (le_max_of_le_right (abs_nonneg a)) hmax (by linarith)) hp0.le)
            hdiff (abs_nonneg _) (by positivity)
  have hstep1 : |(|a + b| ^ p - |a| ^ p - |b| ^ p)| ≤
      K * |a| ^ (p - 1) * |b| + (K + 1) * |b| ^ p := by
    have hpow := add_rpow_le_two_rpow (by linarith : 0 < p - 1) (abs_nonneg a) (abs_nonneg b)
    have hbp : |b| ^ (p - 1) * |b| = |b| ^ p := by
      rw [← Real.rpow_add_one' (abs_nonneg b) (by linarith)]; ring_nf
    calc |(|a + b| ^ p - |a| ^ p - |b| ^ p)|
        ≤ |(|a + b| ^ p - |a| ^ p)| + |b| ^ p := by
          simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) p)] using
            abs_sub (|a + b| ^ p - |a| ^ p) (|b| ^ p)
      _ ≤ p * (|a| + |b|) ^ (p - 1) * |b| + |b| ^ p := add_le_add hmvt le_rfl
      _ ≤ p * (2 ^ (p - 1) * (|a| ^ (p - 1) + |b| ^ (p - 1))) * |b| + |b| ^ p := by
          gcongr
      _ = K * |a| ^ (p - 1) * |b| + K * (|b| ^ (p - 1) * |b|) + |b| ^ p := by dsimp [K]; ring
      _ = K * |a| ^ (p - 1) * |b| + (K + 1) * |b| ^ p := by rw [hbp]; ring
  have hyoung : K * |a| ^ (p - 1) * |b| ≤ ε * |a| ^ p + ((K / t) ^ p / p) * |b| ^ p := by
    have hy := Real.young_inequality_of_nonneg
      (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg a) (p - 1)))
      (mul_nonneg (div_nonneg hK.le ht.le) (abs_nonneg b)) hconj
    have hlhs : (t * |a| ^ (p - 1)) * (K / t * |b|) = K * |a| ^ (p - 1) * |b| := by
      field_simp [ht.ne']
    have htpow : t ^ p' = ε * p' := by
      dsimp [t]
      rw [← Real.rpow_mul (mul_pos hε hconj.pos).le, one_div_mul_cancel hconj.ne_zero,
        Real.rpow_one]
    have hapow : (|a| ^ (p - 1)) ^ p' = |a| ^ p := by
      rw [← Real.rpow_mul (abs_nonneg a)]
      congr 1; dsimp [p']; field_simp [(show p - 1 ≠ 0 by linarith)]
    rw [hlhs, Real.mul_rpow ht.le (Real.rpow_nonneg (abs_nonneg a) (p - 1)), htpow, hapow,
      Real.mul_rpow (div_nonneg hK.le ht.le) (abs_nonneg b)] at hy
    have h1' : ε * p' * |a| ^ p / p' = ε * |a| ^ p := by
      field_simp [hconj.ne_zero]
    have h2' : (K / t) ^ p * |b| ^ p / p = (K / t) ^ p / p * |b| ^ p := by ring
    rwa [h1', h2'] at hy
  calc |(|a + b| ^ p - |a| ^ p - |b| ^ p)|
      ≤ K * |a| ^ (p - 1) * |b| + (K + 1) * |b| ^ p := hstep1
    _ ≤ (ε * |a| ^ p + ((K / t) ^ p / p) * |b| ^ p) + (K + 1) * |b| ^ p :=
        add_le_add hyoung le_rfl
    _ = ε * |a| ^ p + C * |b| ^ p := by dsimp [C]; ring

private def nemFun (p t : ℝ) : ℝ := |t| ^ (p - 2) * t

private lemma abs_nemFun {p : ℝ} (hp : 2 < p) (t : ℝ) : |nemFun p t| = |t| ^ (p - 1) := by
  dsimp [nemFun]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (p - 2)),
    ← Real.rpow_add_one' (abs_nonneg t) (by linarith)]
  ring_nf

private lemma nemFun_of_nonneg {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    nemFun p t = |t| ^ (p - 1) := by
  dsimp [nemFun]
  rw [abs_of_nonneg ht, ← Real.rpow_add_one' ht (by linarith)]; ring_nf

private lemma nemFun_of_nonpos {p t : ℝ} (hp : 2 < p) (ht : t ≤ 0) :
    nemFun p t = -(|t| ^ (p - 1)) := by
  dsimp [nemFun]
  have hneg : t = -|t| := by rw [abs_of_nonpos ht, neg_neg]
  calc |t| ^ (p - 2) * t = |t| ^ (p - 2) * (-|t|) := by rw [← hneg]
    _ = -(|t| ^ (p - 2) * |t|) := by ring
    _ = -(|t| ^ (p - 1)) := by rw [← Real.rpow_add_one' (abs_nonneg t) (by linarith)]; ring_nf

private lemma abs_nemFun_sub_le {p : ℝ} (hp : 2 < p) (a b : ℝ) :
    |nemFun p (a + b) - nemFun p a| ≤
      (p - 1) * (|a| + |b|) ^ (p - 2) * |b| + 2 * |b| ^ (p - 1) := by
  have hp1 : 0 ≤ p - 1 := by linarith
  by_cases hsign : 0 ≤ a * (a + b)
  · have hsame : |nemFun p (a + b) - nemFun p a| = |(|a + b| ^ (p - 1) - |a| ^ (p - 1))| := by
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · have hab : a + b ≤ 0 := nonpos_of_mul_nonneg_right hsign ha
        rw [nemFun_of_nonpos hp hab, nemFun_of_nonpos hp ha.le, neg_sub_neg, abs_sub_comm]
      · simp only [zero_add, abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
        rw [show nemFun p 0 = 0 by simp [nemFun], sub_zero, abs_nemFun hp,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) (p - 1))]
      · have hab : 0 ≤ a + b := nonneg_of_mul_nonneg_right hsign ha
        rw [nemFun_of_nonneg hp hab, nemFun_of_nonneg hp ha.le]
    rw [hsame]
    have h1 := abs_rpow_sub_rpow_le (by linarith : 1 < p - 1) (abs_nonneg (a + b)) (abs_nonneg a)
    have hmax : max |a + b| |a| ≤ |a| + |b| :=
      max_le (abs_add_le a b) (by linarith [abs_nonneg b])
    have hdiff : |(|a + b| - |a|)| ≤ |b| := by
      simpa only [add_sub_cancel_left] using abs_abs_sub_abs_le_abs_sub (a + b) a
    have h2 : |(|a + b| ^ (p - 1) - |a| ^ (p - 1))| ≤ (p - 1) * (|a| + |b|) ^ (p - 2) * |b| := by
      calc |(|a + b| ^ (p - 1) - |a| ^ (p - 1))|
          ≤ (p - 1) * max |a + b| |a| ^ (p - 1 - 1) * |(|a + b| - |a|)| := h1
        _ = (p - 1) * max |a + b| |a| ^ (p - 2) * |(|a + b| - |a|)| := by ring_nf
        _ ≤ (p - 1) * (|a| + |b|) ^ (p - 2) * |b| :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (le_max_of_le_right (abs_nonneg a)) hmax (by linarith))
              hp1) hdiff (abs_nonneg _) (by positivity)
    linarith [Real.rpow_nonneg (abs_nonneg b) (p - 1)]
  · push Not at hsign
    have hab_le : |a + b| ≤ |b| := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
      · have hab : 0 < a + b := pos_of_mul_neg_right hsign ha.le
        rw [abs_of_pos hab, abs_of_pos (by linarith)]; linarith
      · have hab : a + b < 0 := neg_of_mul_neg_right hsign ha.le
        rw [abs_of_neg hab, abs_of_neg (by linarith)]; linarith
    have ha_le : |a| ≤ |b| := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul hsign.ne) with ha | ha
      · have hab : 0 < a + b := pos_of_mul_neg_right hsign ha.le
        rw [abs_of_neg ha, abs_of_pos (by linarith)]; linarith
      · have hab : a + b < 0 := neg_of_mul_neg_right hsign ha.le
        rw [abs_of_pos ha, abs_of_neg (by linarith)]; linarith
    have htri : |nemFun p (a + b) - nemFun p a| ≤ 2 * |b| ^ (p - 1) := by
      calc |nemFun p (a + b) - nemFun p a|
          ≤ |nemFun p (a + b)| + |nemFun p a| := abs_sub _ _
        _ = |a + b| ^ (p - 1) + |a| ^ (p - 1) := by rw [abs_nemFun hp, abs_nemFun hp]
        _ ≤ |b| ^ (p - 1) + |b| ^ (p - 1) :=
            add_le_add (Real.rpow_le_rpow (abs_nonneg _) hab_le hp1)
              (Real.rpow_le_rpow (abs_nonneg _) ha_le hp1)
        _ = 2 * |b| ^ (p - 1) := by ring
    have hnn : 0 ≤ (p - 1) * (|a| + |b|) ^ (p - 2) * |b| := by positivity
    linarith

private lemma nemytskii_pointwise_bound {p : ℝ} (hp : 2 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      |nemFun p (a + b) - nemFun p a - nemFun p b| ^ (p / (p - 1)) ≤
        ε * |a| ^ p + C * |b| ^ p := by
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  let p' : ℝ := p / (p - 1)
  have hp'pos : 0 < p' := by dsimp [p']; positivity
  let K₁ : ℝ := (p - 1) * 2 ^ (p - 2)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  let K₂ : ℝ := K₁ + 3
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  let M₁ : ℝ := 2 ^ p' * K₁ ^ p'
  let M₂ : ℝ := 2 ^ p' * K₂ ^ p'
  have hM₁ : 0 < M₁ := by dsimp [M₁, K₁]; positivity
  let r₁ : ℝ := (p - 1) / (p - 2)
  let r₂ : ℝ := p - 1
  have hconj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hp2).mpr (by linarith), ?_⟩
    simp only [r₁, r₂, inv_div]
    field_simp [hp1.ne']
    ring
  let t : ℝ := (ε * r₁) ^ (1 / r₁)
  have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hconj.pos) _
  let C : ℝ := (M₁ / t) ^ r₂ / r₂ + M₂
  refine ⟨C, by positivity, fun a b ↦ ?_⟩
  have hstep1 : |nemFun p (a + b) - nemFun p a - nemFun p b| ≤
      K₁ * (|a| ^ (p - 2) * |b|) + K₂ * |b| ^ (p - 1) := by
    have hsub := abs_nemFun_sub_le hp a b
    have hpow := add_rpow_le_two_rpow hp2 (abs_nonneg a) (abs_nonneg b)
    have hbp : |b| ^ (p - 2) * |b| = |b| ^ (p - 1) := by
      rw [← Real.rpow_add_one' (abs_nonneg b) (by linarith)]; ring_nf
    calc |nemFun p (a + b) - nemFun p a - nemFun p b|
        ≤ |nemFun p (a + b) - nemFun p a| + |nemFun p b| := abs_sub _ _
      _ = |nemFun p (a + b) - nemFun p a| + |b| ^ (p - 1) := by rw [abs_nemFun hp]
      _ ≤ (p - 1) * (|a| + |b|) ^ (p - 2) * |b| + 3 * |b| ^ (p - 1) := by linarith
      _ ≤ (p - 1) * (2 ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2))) * |b| +
            3 * |b| ^ (p - 1) := by gcongr
      _ = K₁ * (|a| ^ (p - 2) * |b|) + K₁ * (|b| ^ (p - 2) * |b|) + 3 * |b| ^ (p - 1) := by
          dsimp [K₁]; ring
      _ = K₁ * (|a| ^ (p - 2) * |b|) + K₂ * |b| ^ (p - 1) := by rw [hbp]; dsimp [K₂]; ring
  have hstep2 : |nemFun p (a + b) - nemFun p a - nemFun p b| ^ p' ≤
      M₁ * (|a| ^ ((p - 2) * p') * |b| ^ p') + M₂ * |b| ^ p := by
    have hpow1 := Real.rpow_le_rpow (abs_nonneg _) hstep1 hp'pos.le
    have hab_nn : 0 ≤ |a| ^ (p - 2) * |b| :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg a) (p - 2)) (abs_nonneg b)
    have hpow2 := add_rpow_le_two_rpow hp'pos (mul_nonneg hK₁ hab_nn)
      (mul_nonneg hK₂ (Real.rpow_nonneg (abs_nonneg b) (p - 1)))
    have hba : (|a| ^ (p - 2) * |b|) ^ p' = |a| ^ ((p - 2) * p') * |b| ^ p' := by
      rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) (p - 2)) (abs_nonneg b),
        ← Real.rpow_mul (abs_nonneg a)]
    have hbp : (|b| ^ (p - 1)) ^ p' = |b| ^ p := by
      rw [← Real.rpow_mul (abs_nonneg b)]
      congr 1; dsimp [p']; field_simp [hp1.ne']
    calc |nemFun p (a + b) - nemFun p a - nemFun p b| ^ p'
        ≤ (K₁ * (|a| ^ (p - 2) * |b|) + K₂ * |b| ^ (p - 1)) ^ p' := hpow1
      _ ≤ 2 ^ p' * ((K₁ * (|a| ^ (p - 2) * |b|)) ^ p' + (K₂ * |b| ^ (p - 1)) ^ p') := hpow2
      _ = 2 ^ p' * (K₁ ^ p' * (|a| ^ (p - 2) * |b|) ^ p' + K₂ ^ p' * (|b| ^ (p - 1)) ^ p') := by
          rw [Real.mul_rpow hK₁ hab_nn,
            Real.mul_rpow hK₂ (Real.rpow_nonneg (abs_nonneg b) (p - 1))]
      _ = M₁ * (|a| ^ ((p - 2) * p') * |b| ^ p') + M₂ * |b| ^ p := by
          rw [hba, hbp]; dsimp [M₁, M₂]; ring
  have hyoung : M₁ * (|a| ^ ((p - 2) * p') * |b| ^ p') ≤
      ε * |a| ^ p + ((M₁ / t) ^ r₂ / r₂) * |b| ^ p := by
    have hy := Real.young_inequality_of_nonneg
      (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg a) ((p - 2) * p')))
      (mul_nonneg (div_nonneg hM₁.le ht.le) (Real.rpow_nonneg (abs_nonneg b) p')) hconj
    have hlhs : (t * |a| ^ ((p - 2) * p')) * (M₁ / t * |b| ^ p') =
        M₁ * (|a| ^ ((p - 2) * p') * |b| ^ p') := by field_simp [ht.ne']
    have htpow : t ^ r₁ = ε * r₁ := by
      dsimp [t]
      rw [← Real.rpow_mul (mul_pos hε hconj.pos).le, one_div_mul_cancel hconj.ne_zero,
        Real.rpow_one]
    have hapow : (|a| ^ ((p - 2) * p')) ^ r₁ = |a| ^ p := by
      rw [← Real.rpow_mul (abs_nonneg a)]
      congr 1; dsimp [p', r₁]; field_simp [hp1.ne', hp2.ne']
    have hbpow : (|b| ^ p') ^ r₂ = |b| ^ p := by
      rw [← Real.rpow_mul (abs_nonneg b)]
      congr 1; dsimp [p', r₂]; field_simp [hp1.ne']
    rw [hlhs, Real.mul_rpow ht.le (Real.rpow_nonneg (abs_nonneg a) _), htpow, hapow,
      Real.mul_rpow (div_nonneg hM₁.le ht.le) (Real.rpow_nonneg (abs_nonneg b) p'), hbpow] at hy
    have h1' : ε * r₁ * |a| ^ p / r₁ = ε * |a| ^ p := by field_simp [hconj.ne_zero]
    have h2' : (M₁ / t) ^ r₂ * |b| ^ p / r₂ = (M₁ / t) ^ r₂ / r₂ * |b| ^ p := by ring
    rwa [h1', h2'] at hy
  calc |nemFun p (a + b) - nemFun p a - nemFun p b| ^ p'
      ≤ M₁ * (|a| ^ ((p - 2) * p') * |b| ^ p') + M₂ * |b| ^ p := hstep2
    _ ≤ (ε * |a| ^ p + ((M₁ / t) ^ r₂ / r₂) * |b| ^ p) + M₂ * |b| ^ p :=
        add_le_add hyoung le_rfl
    _ = ε * |a| ^ p + C * |b| ^ p := by dsimp [C]; ring

end ElementaryInequalities

/-! ### Brezis--Lieb lemma and Nemytskii derivative splitting -/

section BrezisLiebAndNemytskii

private lemma aestronglyMeasurable_nemFun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 < p) {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ nemFun p (g x)) μ := by
  have hcont : Continuous (fun t : ℝ ↦ nemFun p t) :=
    (Real.continuous_rpow_const (by linarith)).comp continuous_abs |>.mul continuous_id
  exact hcont.comp_aestronglyMeasurable hg

private lemma holderConjugate_div_sub_one {p : ℝ} (hp : 2 < p) :
    (p / (p - 1)).HolderConjugate p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rw [Real.holderConjugate_iff]
  refine ⟨(one_lt_div hp1).mpr (by linarith), ?_⟩
  simp only [inv_div]
  field_simp [hp0.ne', hp1.ne']
  ring

private lemma holder_abs_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 < p) {g h : α → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg_m : AEStronglyMeasurable g μ) (hh_m : AEStronglyMeasurable h μ)
    (hgh_int : Integrable (fun x ↦ g x * h x) μ)
    (hg_int : Integrable (fun x ↦ |g x| ^ (p / (p - 1))) μ)
    (hh_int : Integrable (fun x ↦ |h x| ^ p) μ)
    (hg_le : ∫ x, |g x| ^ (p / (p - 1)) ∂μ ≤ A) (hh_le : ∫ x, |h x| ^ p ∂μ ≤ B) :
    (∫ x, |g x * h x| ∂μ) ≤ A ^ ((p - 1) / p) * B ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let p' : ℝ := p / (p - 1)
  have hp'pos : 0 < p' := div_pos hp0 hp1
  have h1p' : 1 / p' = (p - 1) / p := by dsimp [p']; field_simp [hp0.ne', hp1.ne']
  have hconj : p'.HolderConjugate p := holderConjugate_div_sub_one hp
  have hlint := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hg_m.eNorm hh_m.eNorm
  have hlhs : ENNReal.ofReal (∫ x, |g x * h x| ∂μ) =
      ∫⁻ x, ((fun y ↦ ‖g y‖ₑ) * (fun y ↦ ‖h y‖ₑ)) x ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hgh_int.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, ← ofReal_norm, Real.norm_eq_abs, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg _)]
  have hg_eq : (∫⁻ x, ‖g x‖ₑ ^ p' ∂μ) = ENNReal.ofReal (∫ x, |g x| ^ p' ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p')]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp'pos.le]
  have hh_eq : (∫⁻ x, ‖h x‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ x, |h x| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hh_int
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hbound : ENNReal.ofReal (∫ x, |g x * h x| ∂μ) ≤
      ENNReal.ofReal (A ^ ((p - 1) / p) * B ^ (1 / p)) := by
    have hstep1 : ENNReal.ofReal (∫ x, |g x * h x| ∂μ) ≤
        ENNReal.ofReal A ^ (1 / p') * ENNReal.ofReal B ^ (1 / p) := by
      rw [hlhs]
      refine hlint.trans ?_
      rw [hg_eq, hh_eq]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hg_le) (by positivity))
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hh_le) (by positivity))
    have hrhs : ENNReal.ofReal A ^ (1 / p') * ENNReal.ofReal B ^ (1 / p) =
        ENNReal.ofReal (A ^ ((p - 1) / p) * B ^ (1 / p)) := by
      rw [h1p', ENNReal.ofReal_rpow_of_nonneg hA (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hB (by positivity),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]
    exact hstep1.trans_eq hrhs
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hA _)
    (Real.rpow_nonneg hB _))).mp hbound

private lemma nemFun_mul_integrable_of_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 2 < p) {g h : α → ℝ}
    (hg_m : AEStronglyMeasurable g μ) (hh_m : AEStronglyMeasurable h μ)
    (hg_int : Integrable (fun x ↦ |g x| ^ p) μ)
    (hh_int : Integrable (fun x ↦ |h x| ^ p) μ) :
    Integrable (fun x ↦ |g x| ^ (p - 2) * g x * h x) μ := by
  have hp1 : 0 < p - 1 := by linarith
  let p' : ℝ := p / (p - 1)
  have hconj : p'.HolderConjugate p := holderConjugate_div_sub_one hp
  have hprod_m : AEStronglyMeasurable (fun x ↦ |g x| ^ (p - 2) * g x * h x) μ :=
    (aestronglyMeasurable_nemFun hp hg_m).mul hh_m
  refine ((hg_int.div_const p').add (hh_int.div_const p)).mono' hprod_m (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  have hnem : |(|g x| ^ (p - 2) * g x)| = |g x| ^ (p - 1) := abs_nemFun hp (g x)
  rw [hnem]
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (abs_nonneg (g x)) (p - 1))
    (abs_nonneg (h x)) hconj
  have hapow : (|g x| ^ (p - 1)) ^ p' = |g x| ^ p := by
    rw [← Real.rpow_mul (abs_nonneg (g x))]
    congr 1; dsimp [p']; field_simp [hp1.ne']
  rwa [hapow] at hy

private lemma scalar_holder_rpow_eq {p C₀ a b : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (C₀ * a ^ p) ^ ((p - 1) / p) * (C₀ * b ^ p) ^ (1 / p) = C₀ * a ^ (p - 1) * b := by
  have hp0 : 0 < p := by linarith
  rw [Real.mul_rpow hC₀ (Real.rpow_nonneg ha p), Real.mul_rpow hC₀ (Real.rpow_nonneg hb p),
    ← Real.rpow_mul ha, ← Real.rpow_mul hb]
  have h1 : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  have h2 : p * (1 / p) = 1 := mul_one_div_cancel hp0.ne'
  rw [h1, h2, Real.rpow_one, mul_assoc, mul_left_comm (a ^ (p - 1)) (C₀ ^ (1 / p)),
    ← mul_assoc (C₀ ^ ((p - 1) / p))]
  have hC : C₀ ^ ((p - 1) / p) * C₀ ^ (1 / p) = C₀ := by
    have hsum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
    rw [← Real.rpow_add' hC₀ (by rw [hsum]; norm_num), hsum, Real.rpow_one]
  rw [hC, mul_assoc]

private lemma scalar_holder_eta_eq {p C₀ w b : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀)
    (hb : 0 ≤ b) :
    w ^ ((p - 1) / p) * (C₀ * b ^ p) ^ (1 / p) = C₀ ^ (1 / p) * w ^ (1 / (p / (p - 1))) * b := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have h1p' : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp [hp0.ne', hp1.ne']
  rw [h1p', Real.mul_rpow hC₀ (Real.rpow_nonneg hb p), ← Real.rpow_mul hb,
    mul_one_div_cancel hp0.ne', Real.rpow_one]
  ring

private lemma nemFun_mul_integrable_and_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p C₀ a b : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g h : α → ℝ} (hg_m : AEStronglyMeasurable g μ) (hh_m : AEStronglyMeasurable h μ)
    (hg_int : Integrable (fun x ↦ |g x| ^ p) μ) (hh_int : Integrable (fun x ↦ |h x| ^ p) μ)
    (hg_le : ∫ x, |g x| ^ p ∂μ ≤ C₀ * a ^ p) (hh_le : ∫ x, |h x| ^ p ∂μ ≤ C₀ * b ^ p) :
    Integrable (fun x ↦ |g x| ^ (p - 2) * g x * h x) μ ∧
      (∫ x, |(|g x| ^ (p - 2) * g x * h x)| ∂μ) ≤ C₀ * a ^ (p - 1) * b := by
  have hp1 : 0 < p - 1 := by linarith
  have hint := nemFun_mul_integrable_of_rpow hp hg_m hh_m hg_int hh_int
  refine ⟨hint, ?_⟩
  have hnem_eq : (fun x ↦ |nemFun p (g x)| ^ (p / (p - 1))) = fun x ↦ |g x| ^ p := by
    funext x
    rw [abs_nemFun hp, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; field_simp [hp1.ne']
  have hhold := holder_abs_mul_le hp (mul_nonneg hC₀ (Real.rpow_nonneg ha p))
    (mul_nonneg hC₀ (Real.rpow_nonneg hb p))
    (aestronglyMeasurable_nemFun hp hg_m) hh_m hint
    (hnem_eq.symm ▸ hg_int) hh_int (by rw [hnem_eq]; exact hg_le) hh_le
  exact hhold.trans_eq (scalar_holder_rpow_eq hp hC₀ ha hb)

private lemma nemytskii_splitting_dual_fun {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p C₀ a : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀) (ha : 0 ≤ a) {g d g₀ h : α → ℝ}
    (hD_m : AEStronglyMeasurable (fun x ↦ nemFun p (g x) - nemFun p (d x) - nemFun p (g₀ x)) μ)
    (hh_m : AEStronglyMeasurable h μ)
    (h1 : Integrable (fun x ↦ |g x| ^ (p - 2) * g x * h x) μ)
    (h2 : Integrable (fun x ↦ |g₀ x| ^ (p - 2) * g₀ x * h x) μ)
    (h3 : Integrable (fun x ↦ |d x| ^ (p - 2) * d x * h x) μ)
    (hW_int : Integrable (fun x ↦
      |nemFun p (g x) - nemFun p (d x) - nemFun p (g₀ x)| ^ (p / (p - 1))) μ)
    (hh_int : Integrable (fun x ↦ |h x| ^ p) μ)
    (hh_le : ∫ x, |h x| ^ p ∂μ ≤ C₀ * a ^ p) :
    |(∫ x, |g x| ^ (p - 2) * g x * h x ∂μ) - (∫ x, |g₀ x| ^ (p - 2) * g₀ x * h x ∂μ) -
      (∫ x, |d x| ^ (p - 2) * d x * h x ∂μ)| ≤
      (C₀ ^ (1 / p) * (∫ x,
        |nemFun p (g x) - nemFun p (d x) - nemFun p (g₀ x)| ^ (p / (p - 1)) ∂μ) ^
        (1 / (p / (p - 1)))) * a := by
  let D : α → ℝ := fun x ↦ nemFun p (g x) - nemFun p (d x) - nemFun p (g₀ x)
  have h12 : Integrable (fun x ↦
      (|g x| ^ (p - 2) * g x * h x) - (|g₀ x| ^ (p - 2) * g₀ x * h x)) μ := h1.sub h2
  have hcomb : (∫ x, |g x| ^ (p - 2) * g x * h x ∂μ) - (∫ x, |g₀ x| ^ (p - 2) * g₀ x * h x ∂μ) -
      (∫ x, |d x| ^ (p - 2) * d x * h x ∂μ) = ∫ x, D x * h x ∂μ := by
    rw [← integral_sub h1 h2, ← integral_sub h12 h3]
    congr 1; funext x; dsimp [D, nemFun]; ring
  have hDh_int : Integrable (fun x ↦ D x * h x) μ := by
    have heq : (fun x ↦ D x * h x) = fun x ↦
        (|g x| ^ (p - 2) * g x * h x) - (|g₀ x| ^ (p - 2) * g₀ x * h x) -
          (|d x| ^ (p - 2) * d x * h x) := by funext x; dsimp [D, nemFun]; ring
    rw [heq]; exact (h1.sub h2).sub h3
  have hW_nn : 0 ≤ ∫ x, |D x| ^ (p / (p - 1)) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hcomb]
  have hhold := holder_abs_mul_le hp hW_nn (mul_nonneg hC₀ (Real.rpow_nonneg ha p))
    hD_m hh_m hDh_int hW_int hh_int le_rfl hh_le
  exact (abs_integral_le_integral_abs).trans (hhold.trans_eq (scalar_holder_eta_eq hp hC₀ ha))

private lemma integral_nemFun_mul_eq_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} {d h₁ h₂ h₃ : α → ℝ}
    (h2 : Integrable (fun x ↦ |d x| ^ (p - 2) * d x * h₂ x) μ)
    (h3 : Integrable (fun x ↦ |d x| ^ (p - 2) * d x * h₃ x) μ)
    (hae : ∀ᵐ x ∂μ, h₃ x = h₁ x - h₂ x) :
    (∫ x, |d x| ^ (p - 2) * d x * h₁ x ∂μ) =
      (∫ x, |d x| ^ (p - 2) * d x * h₂ x ∂μ) + (∫ x, |d x| ^ (p - 2) * d x * h₃ x ∂μ) := by
  rw [← integral_add h2 h3]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]; ring

private lemma brezisLieb_fun_tendsto {N : ℕ} {p : ℝ} (hp : 2 < p)
    {g d : ℕ → ℝ^[N] → ℝ} {g₀ : ℝ^[N] → ℝ} {M : ℝ}
    (hg_int : ∀ n, Integrable (fun x ↦ |g n x| ^ p) volume)
    (hd_int : ∀ n, Integrable (fun x ↦ |d n x| ^ p) volume)
    (hg₀_int : Integrable (fun x ↦ |g₀ x| ^ p) volume)
    (hd_bdd : ∀ n, ∫ x, |d n x| ^ p ≤ M)
    (hsub : ∀ n, ∀ᵐ x ∂volume, d n x = g n x - g₀ x)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto (fun n ↦ (∫ x, |g n x| ^ p) - ∫ x, |d n x| ^ p) atTop
      (𝓝 (∫ x, |g₀ x| ^ p)) := by
  have hp0 : 0 < p := by linarith
  let W : ℕ → ℝ^[N] → ℝ := fun n x ↦ |(|g n x| ^ p - |d n x| ^ p - |g₀ x| ^ p)|
  let A : ℕ → ℝ^[N] → ℝ := fun n x ↦ |d n x| ^ p
  let B : ℝ^[N] → ℝ := fun x ↦ |g₀ x| ^ p
  have hW_int : ∀ n, Integrable (W n) volume := fun n ↦
    (((hg_int n).sub (hd_int n)).sub hg₀_int).abs
  have hW_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
    filter_upwards [hae, ae_all_iff.mpr hsub] with x hx hdx
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ p) :=
      (Real.continuous_rpow_const hp0.le).comp continuous_abs
    have h1 : Tendsto (fun n ↦ |g n x| ^ p) atTop (𝓝 (|g₀ x| ^ p)) := (hcont.tendsto _).comp hx
    have h2 : Tendsto (fun n ↦ |d n x| ^ p) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun n ↦ g n x - g₀ x) atTop (𝓝 0) := by
        simpa only [sub_self] using hx.sub_const (g₀ x)
      have h0 : Tendsto (fun n ↦ |g n x - g₀ x| ^ p) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero, Real.zero_rpow hp0.ne'] using
          (hcont.tendsto 0).comp hdiff
      exact h0.congr fun n ↦ by rw [hdx n]
    have h3 : Tendsto (fun n ↦ |g n x| ^ p - |d n x| ^ p - |g₀ x| ^ p) atTop (𝓝 0) := by
      simpa only [sub_zero, sub_self] using (h1.sub h2).sub_const (|g₀ x| ^ p)
    simpa only [W, Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h3
  have hdom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, W n x ≤ ε * A n x + C * B x := by
    intro ε hε
    obtain ⟨C, _, hC⟩ := brezisLieb_pointwise_bound hp hε
    refine ⟨C, fun n ↦ ?_⟩
    filter_upwards [hsub n] with x hx
    have hgn : g n x = d n x + g₀ x := by linarith
    dsimp [W, A, B]
    rw [hgn]
    exact hC (d n x) (g₀ x)
  have hW_lim := tendsto_integral_zero_of_ae_of_le_eps_add hW_int
    (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
    hd_int (fun _ ↦ Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hd_bdd hg₀_int (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hW_ae hdom
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n ↦ ?_) hW_lim
  have hdiff_int : Integrable (fun x ↦ |g n x| ^ p - |d n x| ^ p) volume :=
    (hg_int n).sub (hd_int n)
  rw [Real.norm_eq_abs, ← integral_sub (hg_int n) (hd_int n), ← integral_sub hdiff_int hg₀_int]
  simpa only [Real.norm_eq_abs] using abs_integral_le_integral_abs

private lemma nemytskii_splitting_dual_seq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p C₀ M : ℝ} (hp : 2 < p) (hC₀ : 0 ≤ C₀)
    {g d : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hg_m : ∀ n, AEStronglyMeasurable (g n) μ)
    (hd_m : ∀ n, AEStronglyMeasurable (d n) μ)
    (hg₀_m : AEStronglyMeasurable g₀ μ)
    (hd_int : ∀ n, Integrable (fun x ↦ |d n x| ^ p) μ)
    (hg₀_int : Integrable (fun x ↦ |g₀ x| ^ p) μ)
    (hd_bdd : ∀ n, ∫ x, |d n x| ^ p ∂μ ≤ M)
    (hsub : ∀ n, ∀ᵐ x ∂μ, d n x = g n x - g₀ x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ (n : ℕ) (h : α → ℝ) (a : ℝ), 0 ≤ a →
      AEStronglyMeasurable h μ →
      Integrable (fun x ↦ |g n x| ^ (p - 2) * g n x * h x) μ →
      Integrable (fun x ↦ |g₀ x| ^ (p - 2) * g₀ x * h x) μ →
      Integrable (fun x ↦ |d n x| ^ (p - 2) * d n x * h x) μ →
      Integrable (fun x ↦ |h x| ^ p) μ →
      (∫ x, |h x| ^ p ∂μ ≤ C₀ * a ^ p) →
      |(∫ x, |g n x| ^ (p - 2) * g n x * h x ∂μ) - (∫ x, |g₀ x| ^ (p - 2) * g₀ x * h x ∂μ) -
        (∫ x, |d n x| ^ (p - 2) * d n x * h x ∂μ)| ≤ η n * a := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let p' : ℝ := p / (p - 1)
  have hp'pos : 0 < p' := div_pos hp0 hp1
  let D : ℕ → α → ℝ := fun n x ↦ nemFun p (g n x) - nemFun p (d n x) - nemFun p (g₀ x)
  let W : ℕ → α → ℝ := fun n x ↦ |D n x| ^ p'
  let A : ℕ → α → ℝ := fun n x ↦ |d n x| ^ p
  let B : α → ℝ := fun x ↦ |g₀ x| ^ p
  have hD_m : ∀ n, AEStronglyMeasurable (D n) μ := fun n ↦
    ((aestronglyMeasurable_nemFun hp (hg_m n)).sub
      (aestronglyMeasurable_nemFun hp (hd_m n))).sub (aestronglyMeasurable_nemFun hp hg₀_m)
  have hdom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, ∀ᵐ x ∂μ, W n x ≤ ε * A n x + C * B x := by
    intro ε hε
    obtain ⟨C, _, hC⟩ := nemytskii_pointwise_bound hp hε
    refine ⟨C, fun n ↦ ?_⟩
    filter_upwards [hsub n] with x hx
    have hgn : g n x = d n x + g₀ x := by linarith
    dsimp [W, D, A, B]
    rw [hgn]
    exact hC (d n x) (g₀ x)
  have hW_int : ∀ n, Integrable (W n) μ := by
    intro n
    obtain ⟨C, hC⟩ := hdom 1 one_pos
    have hWm : AEStronglyMeasurable (W n) μ :=
      ((Real.continuous_rpow_const hp'pos.le).comp continuous_abs).comp_aestronglyMeasurable
        (hD_m n)
    refine (((hd_int n).const_mul 1).add (hg₀_int.const_mul C)).mono' hWm ?_
    filter_upwards [hC n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p')]
    exact hx
  have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
    filter_upwards [hae, ae_all_iff.mpr hsub] with x hx hdx
    have hcont : Continuous (fun t : ℝ ↦ nemFun p t) :=
      ((Real.continuous_rpow_const (by linarith)).comp continuous_abs).mul continuous_id
    have h1 : Tendsto (fun n ↦ nemFun p (g n x)) atTop (𝓝 (nemFun p (g₀ x))) :=
      (hcont.tendsto _).comp hx
    have h2 : Tendsto (fun n ↦ nemFun p (d n x)) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun n ↦ g n x - g₀ x) atTop (𝓝 0) := by
        simpa only [sub_self] using hx.sub_const (g₀ x)
      have h0 : Tendsto (fun n ↦ nemFun p (g n x - g₀ x)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, nemFun, abs_zero, mul_zero] using
          (hcont.tendsto 0).comp hdiff
      exact h0.congr fun n ↦ by rw [hdx n]
    have hD0 : Tendsto (fun n ↦ D n x) atTop (𝓝 0) := by
      simpa only [D, sub_zero, sub_self] using (h1.sub h2).sub_const (nemFun p (g₀ x))
    have hcont2 : Continuous (fun t : ℝ ↦ |t| ^ p') :=
      (Real.continuous_rpow_const hp'pos.le).comp continuous_abs
    simpa only [W, Function.comp_def, abs_zero, Real.zero_rpow hp'pos.ne'] using
      (hcont2.tendsto 0).comp hD0
  have hW_lim := tendsto_integral_zero_of_ae_of_le_eps_add hW_int
    (fun _ ↦ Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p')
    hd_int (fun _ ↦ Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hd_bdd hg₀_int (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hW_ae hdom
  let η : ℕ → ℝ := fun n ↦ C₀ ^ (1 / p) * (∫ x, W n x ∂μ) ^ (1 / p')
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have hpow : Tendsto (fun n ↦ (∫ x, W n x ∂μ) ^ (1 / p')) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_pos.mpr hp'pos).ne'] using
        ((Real.continuous_rpow_const (one_div_pos.mpr hp'pos).le).tendsto 0).comp hW_lim
    simpa only [η, mul_zero] using hpow.const_mul (C₀ ^ (1 / p))
  exact ⟨η, hη_lim, fun n h a ha hh_m h1 h2 h3 hh_int hh_le ↦
    nemytskii_splitting_dual_fun hp hC₀ ha (hD_m n) hh_m h1 h2 h3 (hW_int n) hh_int hh_le⟩

private lemma tendsto_of_sub_sub_le {a r η : ℕ → ℝ} {L c : ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hrem : Tendsto r atTop (𝓝 0))
    (hsplit : ∀ n, |a n - L - r n| ≤ η n * c) :
    Tendsto a atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h0 : Tendsto (fun n ↦ a n - L - r n) atTop (𝓝 0) :=
    squeeze_zero_norm hsplit (by simpa only [zero_mul] using hη.mul_const c)
  simpa only [sub_add_cancel, add_zero] using h0.add hrem

private lemma abs_add_lt_of_half_bound {x y z C M d ε p : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hε : 0 < ε) (hxyz : x = y + z) (hy : |y| < ε / 2) (hz : |z| ≤ C * M ^ (p - 1) * d)
    (hd : d < ε / (2 * (C * M ^ (p - 1) + 1))) : |x| < ε := by
  have hpos : 0 < C * M ^ (p - 1) + 1 := by positivity
  have hterm : C * M ^ (p - 1) * (ε / (2 * (C * M ^ (p - 1) + 1))) < ε / 2 := by
    have heq : C * M ^ (p - 1) * (ε / (2 * (C * M ^ (p - 1) + 1))) =
        (ε / 2) * (C * M ^ (p - 1) / (C * M ^ (p - 1) + 1)) := by field_simp [hpos.ne']
    rw [heq]
    have hlt : C * M ^ (p - 1) / (C * M ^ (p - 1) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  have hz' : |z| ≤ C * M ^ (p - 1) * (ε / (2 * (C * M ^ (p - 1) + 1))) :=
    hz.trans (mul_le_mul_of_nonneg_left hd.le (by positivity))
  rw [hxyz]
  exact (abs_add_le y z).trans_lt (by linarith)

private lemma nemFun_mul_compact_tendsto_zero {N : ℕ} {p : ℝ} (hp : 2 < p)
    {d : ℕ → ℝ^[N] → ℝ} {φ : ℝ^[N] → ℝ} {R K M : ℝ} (hK : 0 ≤ K)
    (hsupp : ∀ x, x ∉ ball (0 : ℝ^[N]) R → φ x = 0) (hbd : ∀ x, |φ x| ≤ K)
    (hd_int : ∀ n, Integrable (fun x ↦ |d n x| ^ p) volume)
    (hd_bdd : ∀ n, ∫ x, |d n x| ^ p ≤ M)
    (hdφ_int : ∀ n, Integrable (fun x ↦ |d n x| ^ (p - 2) * d n x * φ x) volume)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ d n x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, |d n x| ^ (p - 2) * d n x * φ x) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let W : ℕ → ℝ^[N] → ℝ := fun n x ↦ |(|d n x| ^ (p - 2) * d n x * φ x)|
  let A : ℕ → ℝ^[N] → ℝ := fun n x ↦ |d n x| ^ p
  let B : ℝ^[N] → ℝ := (ball (0 : ℝ^[N]) R).indicator (fun _ ↦ 1)
  have hB_int : Integrable B volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      isOpen_ball.measurableSet
  have hW_ae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      (Real.continuous_rpow_const hp1.le).comp continuous_abs
    have hpow : Tendsto (fun n ↦ |d n x| ^ (p - 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, Real.zero_rpow hp1.ne'] using
        (hcont.tendsto 0).comp hx
    have hmul : Tendsto (fun n ↦ |d n x| ^ (p - 1) * |φ x|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const |φ x|
    exact hmul.congr fun n ↦ by
      dsimp [W]
      have hnem : |(|d n x| ^ (p - 2) * d n x)| = |d n x| ^ (p - 1) := abs_nemFun hp (d n x)
      rw [abs_mul, hnem]
  have hdom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n, ∀ᵐ x ∂volume, W n x ≤ ε * A n x + C * B x := by
    intro ε hε
    let p' : ℝ := p / (p - 1)
    have hconj : p'.HolderConjugate p := holderConjugate_div_sub_one hp
    let t : ℝ := (ε * p') ^ (1 / p')
    have ht : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hconj.pos) _
    refine ⟨(K / t) ^ p / p, fun n ↦ Eventually.of_forall fun x ↦ ?_⟩
    dsimp [W, A, B]
    have hnem : |(|d n x| ^ (p - 2) * d n x)| = |d n x| ^ (p - 1) := abs_nemFun hp (d n x)
    rw [abs_mul, hnem]
    by_cases hxR : x ∈ ball (0 : ℝ^[N]) R
    · rw [indicator_of_mem hxR]
      have hy := Real.young_inequality_of_nonneg
        (mul_nonneg ht.le (Real.rpow_nonneg (abs_nonneg (d n x)) (p - 1)))
        (div_nonneg hK ht.le) hconj
      have htpow : t ^ p' = ε * p' := by
        dsimp [t]
        rw [← Real.rpow_mul (mul_pos hε hconj.pos).le, one_div_mul_cancel hconj.ne_zero,
          Real.rpow_one]
      have hapow : (|d n x| ^ (p - 1)) ^ p' = |d n x| ^ p := by
        rw [← Real.rpow_mul (abs_nonneg (d n x))]; congr 1; dsimp [p']; field_simp [hp1.ne']
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg (abs_nonneg (d n x)) (p - 1)), htpow, hapow] at hy
      have h1' : ε * p' * |d n x| ^ p / p' = ε * |d n x| ^ p := by field_simp [hconj.ne_zero]
      have hlhs : t * |d n x| ^ (p - 1) * (K / t) = |d n x| ^ (p - 1) * K := by
        field_simp [ht.ne']
      rw [h1', hlhs] at hy
      calc |d n x| ^ (p - 1) * |φ x|
          ≤ |d n x| ^ (p - 1) * K :=
            mul_le_mul_of_nonneg_left (hbd x) (Real.rpow_nonneg (abs_nonneg _) (p - 1))
        _ ≤ ε * |d n x| ^ p + (K / t) ^ p / p * 1 := by linarith
    · rw [hsupp x hxR, abs_zero, mul_zero, indicator_of_notMem hxR, mul_zero, add_zero]
      exact mul_nonneg hε.le (Real.rpow_nonneg (abs_nonneg _) p)
  have hW_lim := tendsto_integral_zero_of_ae_of_le_eps_add
    (fun n ↦ (hdφ_int n).abs) (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
    hd_int (fun _ ↦ Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    hd_bdd hB_int (Eventually.of_forall fun x ↦ by
      dsimp [B]; by_cases hx : x ∈ ball (0 : ℝ^[N]) R <;> simp [hx])
    hW_ae hdom
  exact squeeze_zero_norm (fun _ ↦ abs_integral_le_integral_abs) hW_lim

private lemma aestronglyMeasurable_value_top {N : ℕ} (u : H₀¹(⊤Ω[N])) :
    AEStronglyMeasurable (W1p.value (u : H¹(⊤Ω[N]))) volume :=
  (Lp.aestronglyMeasurable (W1p.value (u : H¹(⊤Ω[N])))).mono_measure
    (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl)

private lemma value_sub_ae_top {N : ℕ} (u v : H₀¹(⊤Ω[N])) :
    ∀ᵐ x ∂volume, W1p.value ((u - v : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x =
      W1p.value (u : H¹(⊤Ω[N])) x - W1p.value (v : H¹(⊤Ω[N])) x := by
  have h := W1p.value_sub_ae (u : H¹(⊤Ω[N])) (v : H¹(⊤Ω[N]))
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  filter_upwards [h] with x hx
  exact hx

/-- Global integrability and Hölder bound for the Nemytskii pairing
`∫ |u|^{p-2} u v` on `H¹(ℝ^N)`. -/
theorem nemytskii_integrable_and_bound {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : H₀¹(⊤Ω[N]),
      Integrable (fun x ↦ |W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) volume ∧
      (∫ x, |(|W1p.value (u : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (u : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x)|) ≤
        C * ‖u‖ ^ (p - 1) * ‖v‖ := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  obtain ⟨C₀, hC₀, hglob⟩ := exists_global_sobolev_rpow_le hp
  exact ⟨C₀, hC₀, fun u v ↦ nemFun_mul_integrable_and_holder hp2 hC₀ (norm_nonneg u) (norm_nonneg v)
    (aestronglyMeasurable_value_top u) (aestronglyMeasurable_value_top v)
    (hglob u).2.1 (hglob v).2.1 (hglob u).2.2 (hglob v).2.2⟩

/-- **Brezis--Lieb lemma on `H¹(ℝ^N)`**: if `(f_n)` is bounded in `H¹(ℝ^N)` and `f_n → f₀` a.e.,
then `∫ |f_n|^p - ∫ |f_n - f₀|^p → ∫ |f₀|^p`. -/
theorem brezisLieb_tendsto {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hbdd : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x))) :
    Tendsto (fun n ↦ (∫ x, |W1p.value (f n : H¹(⊤Ω[N])) x| ^ p) -
        (∫ x, |W1p.value ((f n - f₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p)) atTop
      (𝓝 (∫ x, |W1p.value (f₀ : H¹(⊤Ω[N])) x| ^ p)) := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C₀, hC₀, hglob⟩ := exists_global_sobolev_rpow_le hp
  have hd_bdd : ∀ n, ∫ x, |W1p.value ((f n - f₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ p ≤
      C₀ * (max M 0 + ‖f₀‖) ^ p := fun n ↦
    ((hglob (f n - f₀)).2.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _)
        ((norm_sub_le (f n) f₀).trans (add_le_add ((hM n).trans (le_max_left M 0)) le_rfl))
        hp0.le) hC₀)
  exact brezisLieb_fun_tendsto hp2 (fun n ↦ (hglob (f n)).2.1) (fun n ↦ (hglob (f n - f₀)).2.1)
    (hglob f₀).2.1 hd_bdd (fun n ↦ value_sub_ae_top (f n) f₀) hae

private lemma nemFun_mul_ae_congr_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (d : α → ℝ) {h₁ h₂ : α → ℝ} (hae : h₁ =ᵐ[μ] h₂) :
    (fun x ↦ |d x| ^ (p - 2) * d x * h₁ x) =ᵐ[μ] (fun x ↦ |d x| ^ (p - 2) * d x * h₂ x) :=
  hae.mono fun x hx ↦ congrArg (fun t ↦ |d x| ^ (p - 2) * d x * t) hx

private lemma nemytskii_splitting_dual_aux {N : ℕ} {p M : ℝ} (hp : IsEnergySubcritical N p)
    {f d : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])} (hd_norm : ∀ n, ‖d n‖ ≤ M)
    (hsub : ∀ n, ∀ᵐ x ∂volume, W1p.value (d n : H¹(⊤Ω[N])) x =
      W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x))) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ (n : ℕ) (ψ : H₀¹(⊤Ω[N])),
      |(∫ x, |W1p.value (f n : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (f n : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value (f₀ : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (f₀ : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (d n : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x)| ≤ η n * ‖ψ‖ := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  have hglob_ex := exists_global_sobolev_rpow_le hp
  have hC₀ : 0 ≤ hglob_ex.choose := hglob_ex.choose_spec.1
  have hglob := hglob_ex.choose_spec.2
  have hnem_all := (nemytskii_integrable_and_bound hp).choose_spec.2
  have hd_bdd : ∀ n, ∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ p ≤ hglob_ex.choose * M ^ p := fun n ↦
    ((hglob (d n)).2.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hd_norm n) hp0.le) hC₀)
  have hseq := nemytskii_splitting_dual_seq (α := ℝ^[N]) (μ := volume)
    (g := fun n x ↦ W1p.value (f n : H¹(⊤Ω[N])) x)
    (d := fun n x ↦ W1p.value (d n : H¹(⊤Ω[N])) x)
    (g₀ := fun x ↦ W1p.value (f₀ : H¹(⊤Ω[N])) x)
    hp2 hC₀ (fun n ↦ aestronglyMeasurable_value_top (f n))
    (fun n ↦ aestronglyMeasurable_value_top (d n)) (aestronglyMeasurable_value_top f₀)
    (fun n ↦ (hglob (d n)).2.1) (hglob f₀).2.1 hd_bdd hsub hae
  exact ⟨hseq.choose, hseq.choose_spec.1, fun n ψ ↦
    hseq.choose_spec.2 n (fun x ↦ W1p.value (ψ : H¹(⊤Ω[N])) x) ‖ψ‖ (norm_nonneg ψ)
      (aestronglyMeasurable_value_top ψ) (hnem_all (f n) ψ).1 (hnem_all f₀ ψ).1
      (hnem_all (d n) ψ).1 (hglob ψ).2.1 (hglob ψ).2.2⟩

/-- **Nemytskii derivative splitting in the dual of `H¹(ℝ^N)`**: if `(f_n)` is bounded in `H¹(ℝ^N)`
and `f_n → f₀` a.e., then `|f_n|^{p-2} f_n - |f_0|^{p-2} f_0 - |f_n - f_0|^{p-2} (f_n - f_0) → 0`
strongly in `(H¹(ℝ^N))*`. -/
theorem nemytskii_splitting_dual {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hbdd : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x))) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ (n : ℕ) (ψ : H₀¹(⊤Ω[N])),
      |(∫ x, |W1p.value (f n : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (f n : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value (f₀ : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (f₀ : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x) -
        (∫ x, |W1p.value ((f n - f₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value ((f n - f₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x *
          W1p.value (ψ : H¹(⊤Ω[N])) x)| ≤ η n * ‖ψ‖ := by
  obtain ⟨M, hM⟩ := hbdd
  exact nemytskii_splitting_dual_aux hp (d := fun n ↦ f n - f₀)
    (fun n ↦ (norm_sub_le (f n) f₀).trans
      (add_le_add ((hM n).trans (le_max_left M 0)) le_rfl))
    (fun n ↦ value_sub_ae_top (f n) f₀) hae

private lemma nemytskii_weak_rem_tendsto_zero {N : ℕ} {p M : ℝ} (hp : IsEnergySubcritical N p)
    {d : ℕ → H₀¹(⊤Ω[N])} (hM0 : 0 ≤ M) (hM : ∀ n, ‖d n‖ ≤ M)
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (d n : H¹(⊤Ω[N])) x) atTop (𝓝 0))
    (ψ : H₀¹(⊤Ω[N])) :
    Tendsto (fun n ↦ ∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (d n : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x) atTop (𝓝 0) := by
  have hp2 : 2 < p := (isEnergySubcritical_iff.mp hp).2.1
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  obtain ⟨C_nem, hC_nem, hnem_bd⟩ := nemytskii_integrable_and_bound hp
  obtain ⟨C₀, hC₀, hglob⟩ := exists_global_sobolev_rpow_le hp
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (C_nem * M ^ (p - 1) + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨φ, hψφ⟩ := exists_testFuncToH1_approx ψ hδ
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℝ^[N])
  obtain ⟨Kφ, hKφ⟩ := φ.continuous.norm.bddAbove_range_of_hasCompactSupport
    φ.hasCompactSupport.norm
  have hKφ0 : 0 ≤ Kφ := (norm_nonneg (φ 0)).trans (hKφ ⟨0, rfl⟩)
  have hφ_ae : (W1p.value (testFuncToH1 φ : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] φ :=
    W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ
  have hφ_lim : Tendsto (fun n ↦ ∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (d n : H¹(⊤Ω[N])) x * W1p.value (testFuncToH1 φ : H¹(⊤Ω[N])) x) atTop (𝓝 0) := by
    have hlim0 := nemFun_mul_compact_tendsto_zero hp2 hKφ0
      (fun x hxR ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ hxR (hR hm))
      (fun x ↦ by simpa only [Real.norm_eq_abs] using hKφ ⟨x, rfl⟩)
      (fun n ↦ (hglob (d n)).2.1)
      (fun n ↦ ((hglob (d n)).2.2).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hM n) hp0.le) hC₀))
      (fun n ↦ (hnem_bd (d n) (testFuncToH1 φ)).1.congr
        (nemFun_mul_ae_congr_right (W1p.value (d n : H¹(⊤Ω[N]))) hφ_ae))
      hae
    exact hlim0.congr fun n ↦
      integral_congr_ae (nemFun_mul_ae_congr_right (W1p.value (d n : H¹(⊤Ω[N]))) hφ_ae.symm)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_lim (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have ha : |∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (d n : H¹(⊤Ω[N])) x *
      W1p.value (testFuncToH1 φ : H¹(⊤Ω[N])) x| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hN₀ n hn
  have hb : |∫ x, |W1p.value (d n : H¹(⊤Ω[N])) x| ^ (p - 2) * W1p.value (d n : H¹(⊤Ω[N])) x *
      W1p.value ((ψ - testFuncToH1 φ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x| ≤
      C_nem * M ^ (p - 1) * ‖ψ - testFuncToH1 φ‖ :=
    ((abs_integral_le_integral_abs).trans (hnem_bd (d n) (ψ - testFuncToH1 φ)).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hM n) hp1.le) hC_nem) (norm_nonneg _))
  exact abs_add_lt_of_half_bound hC_nem hM0 hε
    (integral_nemFun_mul_eq_add_sub (hnem_bd (d n) (testFuncToH1 φ)).1
      (hnem_bd (d n) (ψ - testFuncToH1 φ)).1 (value_sub_ae_top ψ (testFuncToH1 φ)))
    ha hb hψφ

/-- Weak continuity of the Nemytskii pairing along bounded weakly + a.e. convergent sequences in
`H¹(ℝ^N)`: `∫ |f_n|^{p-2} f_n ψ → ∫ |f_0|^{p-2} f_0 ψ` for every `ψ ∈ H¹(ℝ^N)`. -/
theorem nemytskii_weak_tendsto {N : ℕ} {p : ℝ} (hp : IsEnergySubcritical N p)
    {f : ℕ → H₀¹(⊤Ω[N])} {f₀ : H₀¹(⊤Ω[N])}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H₀¹(⊤Ω[N]) (f n)) atTop
      (𝓝 (toWeakSpace ℝ H₀¹(⊤Ω[N]) f₀)))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x) atTop
      (𝓝 (W1p.value (f₀ : H¹(⊤Ω[N])) x))) (ψ : H₀¹(⊤Ω[N])) :
    Tendsto (fun n ↦ ∫ x, |W1p.value (f n : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (f n : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x) atTop
      (𝓝 (∫ x, |W1p.value (f₀ : H¹(⊤Ω[N])) x| ^ (p - 2) *
        W1p.value (f₀ : H¹(⊤Ω[N])) x * W1p.value (ψ : H¹(⊤Ω[N])) x)) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  obtain ⟨η, hη, hsplit⟩ := nemytskii_splitting_dual hp ⟨M, fun n ↦ hM (f n) (mem_range_self n)⟩ hae
  have hM'0 : 0 ≤ max M 0 + ‖f₀‖ := add_nonneg (le_max_right M 0) (norm_nonneg f₀)
  have hM' : ∀ n, ‖f n - f₀‖ ≤ max M 0 + ‖f₀‖ := fun n ↦
    (norm_sub_le (f n) f₀).trans (add_le_add ((hM (f n) (mem_range_self n)).trans (le_max_left M 0))
      le_rfl)
  have hd_ae : ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ W1p.value ((f n - f₀ : H₀¹(⊤Ω[N])) : H¹(⊤Ω[N])) x) atTop (𝓝 0) := by
    filter_upwards [hae, ae_all_iff.mpr (fun n ↦ value_sub_ae_top (f n) f₀)] with x hx hsub
    have hdiff : Tendsto (fun n ↦ W1p.value (f n : H¹(⊤Ω[N])) x - W1p.value (f₀ : H¹(⊤Ω[N])) x)
        atTop (𝓝 0) := by simpa only [sub_self] using hx.sub_const (W1p.value (f₀ : H¹(⊤Ω[N])) x)
    exact hdiff.congr fun n ↦ (hsub n).symm
  exact tendsto_of_sub_sub_le hη (nemytskii_weak_rem_tendsto_zero hp hM'0 hM' hd_ae ψ)
    (fun n ↦ hsplit n ψ)

end BrezisLiebAndNemytskii

end TauCeti
