/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Algebraic Core of Bounded Linear Operators and the Volterra Witness

Algebraic core $\mathcal{C}(T)$ of a bounded linear operator $T \in \mathcal{B}(X)$—the largest
$T$-invariant subspace on which $T$ acts surjectively, consisting of vectors admitting unrestricted
backward $T$-orbits—together with its fundamental inclusions ($\mathcal{K}(T) \subseteq
\mathcal{C}(T) \subseteq \mathcal{R}^\infty(T)$), equality with the hyperrange under injectivity,
unique backward-orbit recursion when $T|_{\mathcal{C}(T)}$ is injective, super-exponential
backward-orbit growth for quasinilpotent operators, triviality for nilpotent operators, and the
concrete Volterra integral operator on $L^2([0, 1]; \mathbb{C})$ witnessing an injective,
non-surjective quasinilpotent operator with nontrivial algebraic core.

## Main declarations

* Algebraic core and structural properties: `ContinuousLinearMap.algebraicCore`,
  `ContinuousLinearMap.algebraicCore_def`, `ContinuousLinearMap.mem_algebraicCore_iff`,
  `ContinuousLinearMap.mapsTo_algebraicCore`, `ContinuousLinearMap.map_algebraicCore`,
  `ContinuousLinearMap.le_algebraicCore_of_map_eq`,
  `ContinuousLinearMap.le_algebraicCore_iff_exists_map_eq`,
  `ContinuousLinearMap.analyticCore_le_algebraicCore`,
  `ContinuousLinearMap.algebraicCore_le_hyperrange`,
  `ContinuousLinearMap.algebraicCore_eq_hyperrange_of_map_eq`,
  `ContinuousLinearMap.algebraicCore_eq_hyperrange_of_injective`.
* Bijectivity and backward-orbit recursion on $\mathcal{C}(T)$:
  `ContinuousLinearMap.bijective_restrict_algebraicCore_of_injOn`,
  `ContinuousLinearMap.algebraicCorePreimageIter`,
  `ContinuousLinearMap.algebraicCorePreimageIter_zero`,
  `ContinuousLinearMap.apply_algebraicCorePreimageIter_succ`,
  `ContinuousLinearMap.pow_apply_algebraicCorePreimageIter`,
  `ContinuousLinearMap.eq_algebraicCorePreimageIter_of_orbit`.
* Quasinilpotent backward-orbit growth and nilpotent triviality:
  `IsQuasinilpotent.tendsto_norm_rpow_of_orbit_ne_zero`,
  `IsQuasinilpotent.not_summable_norm_mul_pow_of_orbit_ne_zero`,
  `IsNilpotent.algebraicCore_eq_bot`.
* Concrete Volterra operator witness on $L^2([0, 1]; \mathbb{C})$:
  `ContinuousLinearMap.VolterraL2Space`, `ContinuousLinearMap.volterraL2`,
  `ContinuousLinearMap.volterraL2_ae_eq`, `ContinuousLinearMap.norm_volterraL2_le_one`,
  `ContinuousLinearMap.norm_volterraL2_pow_le`, `ContinuousLinearMap.isQuasinilpotent_volterraL2`,
  `ContinuousLinearMap.injective_volterraL2`, `ContinuousLinearMap.not_surjective_volterraL2`,
  `ContinuousLinearMap.nontrivial_algebraicCore_volterraL2`.

## References

* Phil Howlett, Brendan K Beare, *The natural components of an autoregressive time series on
  Banach space*, arXiv:2609.17960 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Algebraic core of a bounded linear operator -/

namespace ContinuousLinearMap

section AlgebraicCore

variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The *algebraic core* $\mathcal{C}(G)$ of $G \in \mathcal{B}(X)$, consisting of all vectors
$x \in X$ admitting an unrestricted backward $G$-orbit $(u_n)_{n \ge 0}$ with $u_0 = x$ and
$G u_{n+1} = u_n$ for all $n \ge 0$. -/
def algebraicCore (G : X →L[𝕜] X) : Submodule 𝕜 X where
  carrier := {x : X | ∃ u : ℕ → X, u 0 = x ∧ ∀ n : ℕ, G (u (n + 1)) = u n}
  zero_mem' := ⟨fun _ ↦ 0, rfl, fun _ ↦ map_zero G⟩
  add_mem' := by
    rintro x y ⟨u, hu0, huG⟩ ⟨v, hv0, hvG⟩
    exact ⟨fun n ↦ u n + v n, by simp [hu0, hv0], fun n ↦ by simp [map_add, huG, hvG]⟩
  smul_mem' := by
    rintro c x ⟨u, hu0, huG⟩
    exact ⟨fun n ↦ c • u n, by simp [hu0], fun n ↦ by simp [map_smul, huG]⟩

theorem algebraicCore_def {G : X →L[𝕜] X} {x : X} :
    x ∈ G.algebraicCore ↔ ∃ u : ℕ → X, u 0 = x ∧ ∀ n : ℕ, G (u (n + 1)) = u n := Iff.rfl

@[simp, grind =] theorem mem_algebraicCore_iff {G : X →L[𝕜] X} {x : X} :
    x ∈ G.algebraicCore ↔ ∃ u : ℕ → X, u 0 = x ∧ ∀ n : ℕ, G (u (n + 1)) = u n := Iff.rfl

/-- The algebraic core $\mathcal{C}(G)$ is $G$-invariant. -/
theorem mapsTo_algebraicCore (G : X →L[𝕜] X) :
    Set.MapsTo G G.algebraicCore G.algebraicCore := by
  rintro x ⟨u, hu0, huG⟩
  refine ⟨fun n ↦ match n with | 0 => G x | n + 1 => u n, rfl, fun n ↦ ?_⟩
  cases n with
  | zero => simp [hu0]
  | succ n => exact huG n

/-- The algebraic core satisfies $G(\mathcal{C}(G)) = \mathcal{C}(G)$. -/
theorem map_algebraicCore (G : X →L[𝕜] X) :
    G.algebraicCore.map G.toLinearMap = G.algebraicCore := by
  refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact G.mapsTo_algebraicCore hx) ?_
  rintro x ⟨u, hu0, huG⟩
  refine ⟨u 1, ?_, by simpa [hu0] using huG 0⟩
  exact mem_algebraicCore_iff.mpr ⟨fun n ↦ u (n + 1), rfl, fun n ↦ huG (n + 1)⟩

/-- Any submodule $M \le X$ satisfying $G(M) = M$ is contained in $\mathcal{C}(G)$. -/
theorem le_algebraicCore_of_map_eq {G : X →L[𝕜] X} {M : Submodule 𝕜 X}
    (hM : M.map G.toLinearMap = M) : M ≤ G.algebraicCore := by
  have hsurj : ∀ y : M, ∃ z : M, G z = y := by
    intro y
    have hy : (y : X) ∈ M.map G.toLinearMap := hM.symm ▸ y.property
    obtain ⟨z, hz, hGz⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨z, hz⟩, hGz⟩
  intro x hx
  let u : ℕ → M := Nat.rec ⟨x, hx⟩ fun _ y ↦ Classical.choose (hsurj y)
  refine mem_algebraicCore_iff.mpr ⟨Subtype.val ∘ u, ?_, fun n ↦ ?_⟩
  · rfl
  · exact Classical.choose_spec (hsurj (u n))

/-- A submodule $M \le X$ lies in $\mathcal{C}(G)$ iff it is contained in some submodule $N \le X$
satisfying $G(N) = N$. -/
theorem le_algebraicCore_iff_exists_map_eq {G : X →L[𝕜] X} {M : Submodule 𝕜 X} :
    M ≤ G.algebraicCore ↔ ∃ N : Submodule 𝕜 X, M ≤ N ∧ N.map G.toLinearMap = N :=
  ⟨fun h ↦ ⟨G.algebraicCore, h, G.map_algebraicCore⟩,
    fun ⟨_, hMN, hN⟩ ↦ hMN.trans (le_algebraicCore_of_map_eq hN)⟩

/-- The analytic core $\mathcal{K}(G)$ is contained in the algebraic core $\mathcal{C}(G)$. -/
theorem analyticCore_le_algebraicCore (G : X →L[𝕜] X) :
    G.analyticCore ≤ G.algebraicCore := by
  rintro x ⟨u, _, _, hu0, huG, _⟩
  exact ⟨u, hu0, huG⟩

/-- The algebraic core $\mathcal{C}(G)$ is contained in the hyperrange $\mathcal{R}^\infty(G)$. -/
theorem algebraicCore_le_hyperrange (G : X →L[𝕜] X) :
    G.algebraicCore ≤ G.hyperrange := by
  rintro x ⟨u, hu0, huG⟩
  refine mem_hyperrange_iff.mpr fun n ↦ ⟨u n, ?_⟩
  induction n with
  | zero => exact hu0
  | succ n ih => rw [pow_succ, _root_.mul_apply_eq_comp, huG n, ih]

/-- If $G(\mathcal{R}^\infty(G)) = \mathcal{R}^\infty(G)$, then
$\mathcal{C}(G) = \mathcal{R}^\infty(G)$. -/
theorem algebraicCore_eq_hyperrange_of_map_eq {G : X →L[𝕜] X}
    (h : G.hyperrange.map G.toLinearMap = G.hyperrange) :
    G.algebraicCore = G.hyperrange :=
  le_antisymm G.algebraicCore_le_hyperrange (le_algebraicCore_of_map_eq h)

/-- If $G$ is injective, then $\mathcal{C}(G) = \mathcal{R}^\infty(G)$. -/
theorem algebraicCore_eq_hyperrange_of_injective {G : X →L[𝕜] X} (hG : Function.Injective G) :
    G.algebraicCore = G.hyperrange := by
  refine algebraicCore_eq_hyperrange_of_map_eq (le_antisymm ?_ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact G.mapsTo_hyperrange hx
  · intro x hx
    have hx' := mem_hyperrange_iff.mp hx
    obtain ⟨y₀, hy₀⟩ := hx' 1
    have hy₀_mem : y₀ ∈ G.hyperrange := by
      refine mem_hyperrange_iff.mpr fun n ↦ ?_
      obtain ⟨z, hz⟩ := hx' (n + 1)
      refine ⟨z, hG ?_⟩
      calc G ((G ^ n) z) = (G ^ (n + 1)) z := by rw [pow_succ', _root_.mul_apply_eq_comp]
        _ = x := hz
        _ = G y₀ := by simpa using hy₀.symm
    exact ⟨y₀, hy₀_mem, by simpa using hy₀⟩

/-- When $G$ is injective on $\mathcal{C}(G)$, the restriction $G|_{\mathcal{C}(G)}$ is
bijective. -/
theorem bijective_restrict_algebraicCore_of_injOn {G : X →L[𝕜] X}
    (hG : Set.InjOn G G.algebraicCore) :
    Function.Bijective (G.restrict (fun _ hx ↦ G.mapsTo_algebraicCore hx)) := by
  refine ⟨fun x y hxy ↦ Subtype.ext (hG x.property y.property
      (congrArg Subtype.val hxy)), fun y ↦ ?_⟩
  have hy : (y : X) ∈ G.algebraicCore.map G.toLinearMap := G.map_algebraicCore.symm ▸ y.property
  obtain ⟨x, hx, hGx⟩ := Submodule.mem_map.mp hy
  exact ⟨⟨x, hx⟩, Subtype.ext hGx⟩

/-- Unique $n$-step backward preimage along $G|_{\mathcal{C}(G)}$ when $G$ is injective on
$\mathcal{C}(G)$. -/
noncomputable def algebraicCorePreimageIter (G : X →L[𝕜] X) (hG : Set.InjOn G G.algebraicCore)
    (n : ℕ) (x : G.algebraicCore) : G.algebraicCore :=
  ((Equiv.ofBijective (G.restrict (fun _ hx ↦ G.mapsTo_algebraicCore hx))
    (G.bijective_restrict_algebraicCore_of_injOn hG)).symm^[n]) x

@[simp] theorem algebraicCorePreimageIter_zero (G : X →L[𝕜] X)
    (hG : Set.InjOn G G.algebraicCore) (x : G.algebraicCore) :
    algebraicCorePreimageIter G hG 0 x = x := rfl

@[simp] theorem apply_algebraicCorePreimageIter_succ (G : X →L[𝕜] X)
    (hG : Set.InjOn G G.algebraicCore) (n : ℕ) (x : G.algebraicCore) :
    G (algebraicCorePreimageIter G hG (n + 1) x) = algebraicCorePreimageIter G hG n x := by
  let e := Equiv.ofBijective (G.restrict (fun _ hx ↦ G.mapsTo_algebraicCore hx))
    (G.bijective_restrict_algebraicCore_of_injOn hG)
  have hstep : e (e.symm^[n + 1] x) = e.symm^[n] x := by
    rw [Function.iterate_succ_apply', e.apply_symm_apply]
  exact congrArg Subtype.val hstep

@[simp] theorem pow_apply_algebraicCorePreimageIter (G : X →L[𝕜] X)
    (hG : Set.InjOn G G.algebraicCore) (n : ℕ) (x : G.algebraicCore) :
    (G ^ n) (algebraicCorePreimageIter G hG n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, _root_.mul_apply_eq_comp, apply_algebraicCorePreimageIter_succ, ih]

/-- Uniqueness of backward orbits in $\mathcal{C}(G)$ when $G$ is injective on
$\mathcal{C}(G)$. -/
theorem eq_algebraicCorePreimageIter_of_orbit {G : X →L[𝕜] X}
    (hG : Set.InjOn G G.algebraicCore) {x : G.algebraicCore} {u : ℕ → X}
    (hu0 : u 0 = x) (hu : ∀ n : ℕ, G (u (n + 1)) = u n) (n : ℕ) :
    u n = algebraicCorePreimageIter G hG n x := by
  have hu_mem : ∀ k : ℕ, u k ∈ G.algebraicCore := fun k ↦
    ⟨fun m ↦ u (k + m), rfl, fun m ↦ by simpa [Nat.add_assoc] using hu (k + m)⟩
  induction n with
  | zero => exact hu0
  | succ n ih =>
    refine hG (hu_mem (n + 1)) (algebraicCorePreimageIter G hG (n + 1) x).property ?_
    rw [hu n, ih, apply_algebraicCorePreimageIter_succ]

end AlgebraicCore

end ContinuousLinearMap

/-! ### 2. Quasinilpotent backward-orbit growth and nilpotent triviality -/

section QuasinilpotentAndNilpotent

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma tendsto_const_rpow_inv_nat_local {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

/-- If $G \in \mathcal{B}(X)$ is quasinilpotent and $(u_n)_{n \ge 0}$ is a backward $G$-orbit with
$u_0 \ne 0$, then $\|u_n\|^{1/n} \to \infty$ as $n \to \infty$. -/
theorem IsQuasinilpotent.tendsto_norm_rpow_of_orbit_ne_zero {G : X →L[𝕜] X}
    (hG : IsQuasinilpotent G) {u : ℕ → X} (hu0 : u 0 ≠ 0)
    (hu : ∀ n : ℕ, G (u (n + 1)) = u n) :
    Tendsto (fun n : ℕ ↦ ‖u n‖ ^ (n : ℝ)⁻¹) atTop atTop := by
  have hpow : ∀ n : ℕ, (G ^ n) (u n) = u 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, _root_.mul_apply_eq_comp, hu n, ih]
  have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  rw [tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := by positivity
  have hlim0 := tendsto_const_rpow_inv_nat_local hu0_pos
  have hlimG := hG.tendsto_norm_pow_rpow
  have hev0 : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < ‖u 0‖ ^ (n : ℝ)⁻¹ :=
    hlim0.eventually_const_lt (by norm_num)
  have hevG : ∀ᶠ n : ℕ in atTop, ‖G ^ n‖ ^ (n : ℝ)⁻¹ < 1 / (2 * M) :=
    hlimG.eventually_lt_const (by positivity)
  filter_upwards [hev0, hevG, eventually_ge_atTop 1] with n hn0 hnG hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hle0 : ‖u 0‖ ≤ ‖G ^ n‖ * ‖u n‖ := by
    calc ‖u 0‖ = ‖(G ^ n) (u n)‖ := congrArg norm (hpow n).symm
      _ ≤ ‖G ^ n‖ * ‖u n‖ := ContinuousLinearMap.le_opNorm (G ^ n) (u n)
  have hle_rpow : ‖u 0‖ ^ (n : ℝ)⁻¹ ≤ ‖G ^ n‖ ^ (n : ℝ)⁻¹ * ‖u n‖ ^ (n : ℝ)⁻¹ := by
    calc ‖u 0‖ ^ (n : ℝ)⁻¹ ≤ (‖G ^ n‖ * ‖u n‖) ^ (n : ℝ)⁻¹ := by gcongr
      _ = ‖G ^ n‖ ^ (n : ℝ)⁻¹ * ‖u n‖ ^ (n : ℝ)⁻¹ :=
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
  have hprod : (1 / 2 : ℝ) < (1 / (2 * M)) * ‖u n‖ ^ (n : ℝ)⁻¹ := by
    refine hn0.trans_le (hle_rpow.trans ?_)
    exact mul_le_mul_of_nonneg_right hnG.le (by positivity)
  have hM_le : M ≤ ‖u n‖ ^ (n : ℝ)⁻¹ := by
    have hmul := mul_lt_mul_of_pos_left hprod (by positivity : 0 < 2 * M)
    have h1 : 2 * M * (1 / 2 : ℝ) = M := by ring
    have h2 : 2 * M * ((1 / (2 * M)) * ‖u n‖ ^ (n : ℝ)⁻¹) = ‖u n‖ ^ (n : ℝ)⁻¹ := by
      field_simp
    linarith
  exact (le_max_left B 1).trans hM_le

/-- If $G \in \mathcal{B}(X)$ is quasinilpotent and $(u_n)_{n \ge 0}$ is a backward $G$-orbit with
$u_0 \ne 0$, then $\sum_{n=0}^\infty \|u_n\| r^n$ diverges for every $r \in (0, 1)$. -/
theorem IsQuasinilpotent.not_summable_norm_mul_pow_of_orbit_ne_zero {G : X →L[𝕜] X}
    (hG : IsQuasinilpotent G) {u : ℕ → X} (hu0 : u 0 ≠ 0)
    (hu : ∀ n : ℕ, G (u (n + 1)) = u n) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Summable (fun n : ℕ ↦ ‖u n‖ * r ^ n) := by
  intro hsum
  have hlim0 : Tendsto (fun n : ℕ ↦ ‖u n‖ * r ^ n) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hev_le : ∀ᶠ n : ℕ in atTop, ‖u n‖ ^ (n : ℝ)⁻¹ ≤ r⁻¹ := by
    filter_upwards [hlim0.eventually_le_const zero_lt_one, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnonneg : 0 ≤ ‖u n‖ * r ^ n := mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le n)
    have hrpow : (‖u n‖ * r ^ n) ^ (n : ℝ)⁻¹ ≤ (1 : ℝ) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow hnonneg hn (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow (norm_nonneg _) (pow_nonneg hr.1.le n),
      Real.pow_rpow_inv_natCast hr.1.le (Nat.one_le_iff_ne_zero.mp hn1),
      Real.one_rpow] at hrpow
    rw [inv_eq_one_div r, le_div_iff₀ hr.1]
    linarith
  have hev_gt : ∀ᶠ n : ℕ in atTop, r⁻¹ < ‖u n‖ ^ (n : ℝ)⁻¹ :=
    (hG.tendsto_norm_rpow_of_orbit_ne_zero hu0 hu).eventually_gt_atTop r⁻¹
  obtain ⟨n, hle, hgt⟩ := (hev_le.and hev_gt).exists
  linarith

/-- The algebraic core of a nilpotent bounded linear operator is trivial. -/
theorem IsNilpotent.algebraicCore_eq_bot {G : X →L[𝕜] X} (hG : IsNilpotent G) :
    G.algebraicCore = ⊥ := by
  obtain ⟨k, hk⟩ := hG
  rw [eq_bot_iff]
  rintro x ⟨u, hu0, huG⟩
  have hpow : ∀ n : ℕ, (G ^ n) (u n) = u 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [_root_.pow_succ, _root_.mul_apply_eq_comp, huG n, ih]
  rw [Submodule.mem_bot, ← hu0, ← hpow k, hk, zero_apply]

end QuasinilpotentAndNilpotent

end

/-! ### 3. Concrete Volterra operator witness on $L^2([0, 1]; \mathbb{C})$ -/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ContinuousLinearMap

section VolterraWitness

/-- The complex Hilbert space $L^2([0, 1]; \mathbb{C})$ equipped with restricted Lebesgue
measure. -/
noncomputable abbrev VolterraL2Space :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

private noncomputable abbrev unitIccMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isFiniteMeasure_unitIcc : IsFiniteMeasure unitIccMeasure :=
  ⟨by rw [unitIccMeasure, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private noncomputable def volterraRaw (f : VolterraL2Space) (r : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..r, (f : ℝ → ℂ) s

private lemma intervalIntegrable_volterraL2Space (f : VolterraL2Space) :
    IntervalIntegrable (f : ℝ → ℂ) volume 0 1 := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  have hint : IntegrableOn (f : ℝ → ℂ) (Set.Icc (0 : ℝ) 1) volume :=
    (Lp.memLp f).integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hint.mono_set Set.Ioc_subset_Icc_self

private lemma continuousOn_primitive_unitIcc {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume 0 1) :
    ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (Set.Icc (0 : ℝ) 1) := by
  have hre : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (g s).re) (Set.Icc (0 : ℝ) 1) := by
    have hac := (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (f := fun s ↦ (g s).re) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (0 : ℝ))
      ⟨hg.1.re, hg.2.re⟩ Set.left_mem_uIcc).continuousOn
    rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hac
  have him : ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, (g s).im) (Set.Icc (0 : ℝ) 1) := by
    have hac := (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      (f := fun s ↦ (g s).im) (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (0 : ℝ))
      ⟨hg.1.im, hg.2.im⟩ Set.left_mem_uIcc).continuousOn
    rwa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hac
  have heq : Set.EqOn (fun r ↦ ∫ s in (0 : ℝ)..r, g s)
      (fun r ↦ ((∫ s in (0 : ℝ)..r, (g s).re : ℝ) : ℂ) +
        ((∫ s in (0 : ℝ)..r, (g s).im : ℝ) : ℂ) * Complex.I) (Set.Icc (0 : ℝ) 1) := by
    intro r hr
    dsimp only
    have hr' : r ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr
    have hgr : IntervalIntegrable g volume 0 r :=
      hg.mono_set (Set.uIcc_subset_Icc Set.left_mem_uIcc hr')
    have h1 : Complex.reCLM (∫ s in (0 : ℝ)..r, g s) = ∫ s in (0 : ℝ)..r, (g s).re :=
      (Complex.reCLM.intervalIntegral_comp_comm hgr).symm
    have h2 : Complex.imCLM (∫ s in (0 : ℝ)..r, g s) = ∫ s in (0 : ℝ)..r, (g s).im :=
      (Complex.imCLM.intervalIntegral_comp_comm hgr).symm
    rw [← h1, ← h2]
    exact (Complex.re_add_im _).symm
  exact ((Complex.continuous_ofReal.comp_continuousOn hre).add
    ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)).congr heq

private lemma memLp_of_continuousOn_unitIcc {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) : MemLp g 2 unitIccMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact hC r hr

private lemma norm_toLp_le_of_bound_unitIcc {g : ℝ → ℂ} (hg : MemLp g 2 unitIccMeasure)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖g r‖ ≤ C) :
    ‖hg.toLp g‖ ≤ C := by
  have hae : ∀ᵐ r ∂unitIccMeasure, ‖(hg.toLp g : ℝ → ℂ) r‖ ≤ C := by
    filter_upwards [hg.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with r hgr hr
    rw [hgr]
    exact hC r hr
  simpa [unitIccMeasure, measureUnivNNReal] using Lp.norm_le_of_ae_bound hC0 hae

private lemma norm_volterraRaw_le {f : VolterraL2Space} {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : ‖volterraRaw f r‖ ≤ Real.sqrt r * ‖f‖ := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  let ind : ℝ → ℂ := Set.indicator (Set.Ioc 0 r) (fun _ ↦ (1 : ℂ))
  have hind : MemLp ind 2 unitIccMeasure :=
    MemLp.indicator measurableSet_Ioc.nullMeasurableSet (memLp_const (1 : ℂ))
  let χ : VolterraL2Space := hind.toLp ind
  have hinner : inner ℂ χ f = volterraRaw f r := by
    rw [L2.inner_def]
    have hae : (fun s ↦ inner ℂ ((χ : ℝ → ℂ) s) ((f : ℝ → ℂ) s)) =ᵐ[unitIccMeasure]
        (Set.Ioc 0 r).indicator (f : ℝ → ℂ) := by
      filter_upwards [hind.coeFn_toLp] with s hs
      rw [hs]
      by_cases hsr : s ∈ Set.Ioc 0 r <;> simp [ind, hsr]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)),
      volterraRaw, intervalIntegral.integral_of_le hr.1]
  have hχ_sq : ‖χ‖ ^ 2 = r := by
    have hself : inner ℂ χ χ = (r : ℂ) := by
      rw [L2.inner_def]
      have hae : (fun s ↦ inner ℂ ((χ : ℝ → ℂ) s) ((χ : ℝ → ℂ) s)) =ᵐ[unitIccMeasure]
          (Set.Ioc 0 r).indicator (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [hind.coeFn_toLp] with s hs
        rw [hs]
        by_cases hsr : s ∈ Set.Ioc 0 r <;> simp [ind, hsr]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)),
        setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hr.1)]
      simp
    have hre := congrArg Complex.re hself
    rw [inner_self_eq_norm_sq_to_K] at hre
    simpa [sq] using hre
  have hχ_norm : ‖χ‖ = Real.sqrt r := by
    rw [← Real.sqrt_sq (norm_nonneg χ), hχ_sq]
  calc ‖volterraRaw f r‖ = ‖inner ℂ χ f‖ := by rw [hinner]
    _ ≤ ‖χ‖ * ‖f‖ := norm_inner_le_norm χ f
    _ = Real.sqrt r * ‖f‖ := by rw [hχ_norm]

private lemma memLp_volterraRaw (f : VolterraL2Space) :
    MemLp (volterraRaw f) 2 unitIccMeasure :=
  memLp_of_continuousOn_unitIcc
    (continuousOn_primitive_unitIcc (intervalIntegrable_volterraL2Space f))

private lemma norm_toLp_volterraRaw_le (f : VolterraL2Space) :
    ‖(memLp_volterraRaw f).toLp (volterraRaw f)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine norm_toLp_le_of_bound_unitIcc (memLp_volterraRaw f) (norm_nonneg f) fun r hr ↦ ?_
  calc ‖volterraRaw f r‖ ≤ Real.sqrt r * ‖f‖ := norm_volterraRaw_le hr
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hr.2) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

/-- The classical Volterra integral operator $(V f)(r) = \int_0^r f(s)\,ds$ on
$L^2([0, 1]; \mathbb{C})$. -/
noncomputable def volterraL2 : VolterraL2Space →L[ℂ] VolterraL2Space :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_volterraRaw f).toLp (volterraRaw f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_volterraRaw (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_volterraRaw f).toLp (volterraRaw f))
            ((memLp_volterraRaw g).toLp (volterraRaw g)),
          (memLp_volterraRaw f).coeFn_toLp, (memLp_volterraRaw g).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with r hfg hadd hf hg hr
        rw [hfg, hadd, Pi.add_apply, hf, hg, volterraRaw, volterraRaw, volterraRaw,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
          intervalIntegral.integral_of_le hr.1]
        have hsub : Set.Ioc 0 r ⊆ Set.Icc 0 1 :=
          Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
        have hae := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add f g)
        rw [integral_congr_ae hae]
        have hint_f : IntegrableOn (f : ℝ → ℂ) (Set.Ioc 0 r) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegrable_volterraL2Space f)).mono_set (Set.Ioc_subset_Ioc_right hr.2)
        have hint_g : IntegrableOn (g : ℝ → ℂ) (Set.Ioc 0 r) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
            (intervalIntegrable_volterraL2Space g)).mono_set (Set.Ioc_subset_Ioc_right hr.2)
        exact integral_add hint_f hint_g
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_volterraRaw (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_volterraRaw f).toLp (volterraRaw f)),
          (memLp_volterraRaw f).coeFn_toLp,
          ae_restrict_mem measurableSet_Icc] with r hcf hsmul hf hr
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf, volterraRaw, volterraRaw,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        have hsub : Set.Ioc 0 r ⊆ Set.Icc 0 1 :=
          Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
        have hae := ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c f)
        rw [integral_congr_ae hae]
        exact integral_smul c (f : ℝ → ℂ) }
    1
    norm_toLp_volterraRaw_le

private lemma volterraL2_apply (f : VolterraL2Space) :
    volterraL2 f = (memLp_volterraRaw f).toLp (volterraRaw f) := rfl

/-- Pointwise almost-everywhere action of `volterraL2` on $[0, 1]$. -/
theorem volterraL2_ae_eq (f : VolterraL2Space) :
    (volterraL2 f : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun r ↦ ∫ s in (0 : ℝ)..r, (f : ℝ → ℂ) s := by
  rw [volterraL2_apply]
  exact (memLp_volterraRaw f).coeFn_toLp

/-- The Volterra operator on $L^2([0, 1]; \mathbb{C})$ is a contraction: $\|V\| \le 1$. -/
theorem norm_volterraL2_le_one : ‖volterraL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one norm_toLp_volterraRaw_le

private noncomputable def volterraIter : ℕ → VolterraL2Space → ℝ → ℂ
  | 0, f, r => (f : ℝ → ℂ) r
  | n + 1, f, r => ∫ s in (0 : ℝ)..r, volterraIter n f s

private lemma continuousOn_volterraIter (n : ℕ) (f : VolterraL2Space) :
    ContinuousOn (volterraIter (n + 1) f) (Set.Icc (0 : ℝ) 1) := by
  induction n with
  | zero => exact continuousOn_primitive_unitIcc (intervalIntegrable_volterraL2Space f)
  | succ n ih => exact continuousOn_primitive_unitIcc (ih.intervalIntegrable_of_Icc zero_le_one)

private lemma coeFn_pow_volterraL2 (n : ℕ) (f : VolterraL2Space) :
    (((volterraL2 ^ n) f : VolterraL2Space) : ℝ → ℂ) =ᵐ[unitIccMeasure] volterraIter n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp]
    filter_upwards [volterraL2_ae_eq ((volterraL2 ^ n) f),
      ae_restrict_mem measurableSet_Icc] with r hr_ae hr
    rw [hr_ae, volterraIter, intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_of_le hr.1]
    have hsub : Set.Ioc 0 r ⊆ Set.Icc 0 1 :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub ih)

private lemma integral_pow_zero_right (m : ℕ) (r : ℝ) :
    ∫ s in (0 : ℝ)..r, s ^ m = r ^ (m + 1) / (m + 1 : ℝ) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (s ^ m) s := by
    intro s _
    have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact ((hasDerivAt_pow (m + 1) s).div_const (m + 1 : ℝ)).congr_deriv (by
      rw [Nat.cast_add_one, Nat.add_sub_cancel]
      field_simp)
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ m) volume 0 r :=
    (continuous_pow m).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma norm_volterraIter_succ_le (m : ℕ) (f : VolterraL2Space) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ‖volterraIter (m + 1) f r‖ ≤ (r ^ m / (m.factorial : ℝ)) * ‖f‖ := by
  induction m generalizing r with
  | zero =>
    simp only [Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact (norm_volterraRaw_le hr).trans
      ((mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hr.2) (norm_nonneg f)).trans_eq
        (one_mul _))
  | succ m ih =>
    have hint_lhs : IntervalIntegrable (fun s ↦ ‖volterraIter (m + 1) f s‖) volume 0 r :=
      ((continuousOn_volterraIter m f).norm.mono
        (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
    have hconst : (fun s : ℝ ↦ (s ^ m / (m.factorial : ℝ)) * ‖f‖) =
        fun s : ℝ ↦ (‖f‖ / (m.factorial : ℝ)) * s ^ m := by
      ext s; ring
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ (s ^ m / (m.factorial : ℝ)) * ‖f‖) volume 0 r :=
      (((continuous_pow m).div_const _).mul_const _).intervalIntegrable 0 r
    calc ‖volterraIter (m + 2) f r‖
        = ‖∫ s in (0 : ℝ)..r, volterraIter (m + 1) f s‖ := rfl
      _ ≤ ∫ s in (0 : ℝ)..r, ‖volterraIter (m + 1) f s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hr.1
      _ ≤ ∫ s in (0 : ℝ)..r, (s ^ m / (m.factorial : ℝ)) * ‖f‖ :=
          intervalIntegral.integral_mono_on hr.1 hint_lhs hint_rhs fun s hs ↦
            ih ⟨hs.1, hs.2.trans hr.2⟩
      _ = (‖f‖ / (m.factorial : ℝ)) * ∫ s in (0 : ℝ)..r, s ^ m := by
          rw [hconst, intervalIntegral.integral_const_mul]
      _ = (‖f‖ / (m.factorial : ℝ)) * (r ^ (m + 1) / (m + 1 : ℝ)) := by
          rw [integral_pow_zero_right]
      _ = (r ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖f‖ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
          field_simp

/-- Iterated norm decay $\|V^n\| \le 1 / (n - 1)!$ for the Volterra operator on
$L^2([0, 1]; \mathbb{C})$. -/
theorem norm_volterraL2_pow_le (n : ℕ) :
    ‖volterraL2 ^ n‖ ≤ 1 / ((n - 1).factorial : ℝ) := by
  cases n with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    have hae : ∀ᵐ r ∂unitIccMeasure,
        ‖(((volterraL2 ^ (m + 1)) f : VolterraL2Space) : ℝ → ℂ) r‖ ≤
          (1 / (m.factorial : ℝ)) * ‖f‖ := by
      filter_upwards [coeFn_pow_volterraL2 (m + 1) f,
        ae_restrict_mem measurableSet_Icc] with r hr_ae hr
      rw [hr_ae]
      refine (norm_volterraIter_succ_le m f hr).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_one₀ hr.1 hr.2) (by positivity)) (norm_nonneg f)
    simpa [unitIccMeasure, measureUnivNNReal] using Lp.norm_le_of_ae_bound (by positivity) hae

/-- The Volterra operator on $L^2([0, 1]; \mathbb{C})$ is quasinilpotent. -/
theorem isQuasinilpotent_volterraL2 : IsQuasinilpotent volterraL2 := by
  rw [isQuasinilpotent_iff_tendsto_norm_pow_rpow, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 4 / ε
  have hM : 0 < M := by positivity
  have hlim_fact : Tendsto (fun k : ℕ ↦ M ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial M).tendsto_atTop_zero
  have hev_fact : ∀ᶠ n : ℕ in atTop, M ^ (n - 1) / ((n - 1).factorial : ℝ) ≤ 1 :=
    (tendsto_sub_atTop_nat 1).eventually (Tendsto.eventually_le_const zero_lt_one hlim_fact)
  have hev_pow2 : ∀ᶠ n : ℕ in atTop, M ≤ (2 : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_fact.and (hev_pow2.and (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hfact, hpow2, hn1⟩ := hN n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn1)
  rw [Nat.succ_sub_one] at hfact
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hinv_fact : 1 / (k.factorial : ℝ) ≤ M⁻¹ ^ k := by
    rw [one_div, inv_pow]
    exact inv_anti₀ (by positivity) ((div_le_one (by positivity)).mp hfact)
  have hpow_le : M⁻¹ ^ k ≤ (2 * M⁻¹) ^ (k + 1) := by
    calc M⁻¹ ^ k = M * M⁻¹ ^ (k + 1) := by
          rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
      _ ≤ (2 : ℝ) ^ (k + 1) * M⁻¹ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ = (2 * M⁻¹) ^ (k + 1) := (mul_pow 2 M⁻¹ (k + 1)).symm
  have hnorm_le : ‖volterraL2 ^ (k + 1)‖ ≤ (2 * M⁻¹) ^ (k + 1) :=
    (norm_volterraL2_pow_le (k + 1)).trans (hinv_fact.trans hpow_le)
  have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  calc ‖volterraL2 ^ (k + 1)‖ ^ ((k + 1 : ℕ) : ℝ)⁻¹
      ≤ ((2 * M⁻¹) ^ (k + 1)) ^ ((k + 1 : ℕ) : ℝ)⁻¹ := by gcongr
    _ = 2 * M⁻¹ := Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero k)
    _ < ε := by
        have h_eq : 2 * M⁻¹ = ε / 2 := by
          dsimp [M]
          field_simp
          ring
        linarith

/-- The Volterra operator on $L^2([0, 1]; \mathbb{C})$ is injective. -/
theorem injective_volterraL2 : Function.Injective volterraL2 := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hae0 : volterraRaw f =ᵐ[unitIccMeasure] (0 : ℝ → ℂ) := by
    filter_upwards [volterraL2_ae_eq f, Lp.coeFn_zero ℂ 2 unitIccMeasure] with r hr1 hr0
    dsimp [volterraRaw]
    rw [← hr1, hf]
    simpa using hr0
  have heq_Icc : Set.EqOn (volterraRaw f) (0 : ℝ → ℂ) (Set.Icc (0 : ℝ) 1) :=
    volume.eqOn_Icc_of_ae_eq zero_ne_one hae0
      (continuousOn_primitive_unitIcc (intervalIntegrable_volterraL2Space f))
      continuousOn_const
  have hderiv := (intervalIntegrable_volterraL2Space f).ae_hasDerivAt_integral
  apply Lp.ext
  have hae_Ioo : ∀ᵐ r ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (f : ℝ → ℂ) r = (0 : ℝ → ℂ) r := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with r hr hmem
    have huIcc : r ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Ioo_subset_Icc_self hmem
    have h0Icc : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := Set.left_mem_uIcc
    have hd1 : HasDerivAt (volterraRaw f) ((f : ℝ → ℂ) r) r := hr huIcc 0 h0Icc
    have hev : volterraRaw f =ᶠ[𝓝 r] (0 : ℝ → ℂ) := by
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
      exact heq_Icc (Set.Ioo_subset_Icc_self hs)
    have hd0 : HasDerivAt (volterraRaw f) 0 r :=
      (hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hev
    exact hd1.unique hd0
  have hae_Icc : (f : ℝ → ℂ) =ᵐ[unitIccMeasure] (0 : ℝ → ℂ) := by
    have hmeas_eq : unitIccMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    change (f : ℝ → ℂ) =ᵐ[unitIccMeasure] (0 : ℝ → ℂ)
    rw [hmeas_eq]
    exact hae_Ioo
  filter_upwards [hae_Icc, Lp.coeFn_zero ℂ 2 unitIccMeasure] with r hr1 hr0
  rw [hr1]
  simpa using hr0.symm

/-- The Volterra operator on $L^2([0, 1]; \mathbb{C})$ is not surjective (for instance, the
constant function $1$ is not in its range). -/
theorem not_surjective_volterraL2 : ¬ Function.Surjective volterraL2 := by
  have : IsFiniteMeasure unitIccMeasure := isFiniteMeasure_unitIcc
  let c₁ : VolterraL2Space := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj c₁
  have hae1 : volterraRaw f =ᵐ[unitIccMeasure] fun _ ↦ (1 : ℂ) := by
    filter_upwards [volterraL2_ae_eq f, (memLp_const (1 : ℂ)).coeFn_toLp] with r hr1 hrc
    dsimp [volterraRaw]
    rw [← hr1, hf, hrc]
  have heq_Icc : Set.EqOn (volterraRaw f) (fun _ ↦ (1 : ℂ)) (Set.Icc (0 : ℝ) 1) :=
    volume.eqOn_Icc_of_ae_eq zero_ne_one hae1
      (continuousOn_primitive_unitIcc (intervalIntegrable_volterraL2Space f))
      continuousOn_const
  have h0 := heq_Icc (Set.left_mem_Icc.mpr zero_le_one)
  simp [volterraRaw] at h0

private noncomputable def volterraSmoothSeed (n : ℕ) (s : ℝ) : ℂ :=
  Complex.ofReal (iteratedDeriv n expNegInvGlue s)

private lemma memLp_volterraSmoothSeed (n : ℕ) :
    MemLp (volterraSmoothSeed n) 2 unitIccMeasure := by
  refine memLp_of_continuousOn_unitIcc ?_
  have hcont : Continuous (iteratedDeriv n expNegInvGlue) :=
    expNegInvGlue.contDiff.continuous_iteratedDeriv' n
  exact (Complex.continuous_ofReal.comp hcont).continuousOn

private lemma iteratedDeriv_expNegInvGlue_zero (n : ℕ) :
    iteratedDeriv n expNegInvGlue 0 = 0 := by
  have hneg : ∀ x : ℝ, x < 0 → iteratedDeriv n expNegInvGlue x = 0 := by
    intro x hx
    have hev : expNegInvGlue =ᶠ[𝓝 x] (0 : ℝ → ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [← iteratedDerivWithin_univ,
      (hev.filter_mono nhdsWithin_le_nhds).iteratedDerivWithin_eq (by simp [hx.le]),
      iteratedDerivWithin_univ, iteratedDeriv_const_zero]
  have hcont : ContinuousAt (iteratedDeriv n expNegInvGlue) 0 :=
    (expNegInvGlue.contDiff.continuous_iteratedDeriv' n).continuousAt
  have hlim1 : Tendsto (iteratedDeriv n expNegInvGlue) (𝓝[<] 0)
      (𝓝 (iteratedDeriv n expNegInvGlue 0)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (iteratedDeriv n expNegInvGlue) (𝓝[<] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hneg x hx).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-- The algebraic core $\mathcal{C}(V)$ of the Volterra operator on $L^2([0, 1]; \mathbb{C})$ is
nontrivial, witnessed by the $C^\infty$ flat function $s \mapsto e^{-1/s}\mathbf{1}_{(0,1]}(s)$
whose iterated derivatives all vanish at $0$. -/
theorem nontrivial_algebraicCore_volterraL2 : Nontrivial volterraL2.algebraicCore := by
  let u : ℕ → VolterraL2Space := fun n ↦ (memLp_volterraSmoothSeed n).toLp (volterraSmoothSeed n)
  have hu_step : ∀ n : ℕ, volterraL2 (u (n + 1)) = u n := by
    intro n
    apply Lp.ext
    filter_upwards [volterraL2_ae_eq (u (n + 1)), (memLp_volterraSmoothSeed n).coeFn_toLp,
      ae_restrict_mem measurableSet_Icc] with r hrV hrun hr
    rw [hrV, hrun, intervalIntegral.integral_of_le hr.1]
    have hae : (u (n + 1) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioc 0 r)]
        volterraSmoothSeed (n + 1) :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2))
        (memLp_volterraSmoothSeed (n + 1)).coeFn_toLp
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hr.1]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (volterraSmoothSeed n) (volterraSmoothSeed (n + 1) s) s := by
      intro s _
      have hd_real : HasDerivAt (iteratedDeriv n expNegInvGlue)
          (iteratedDeriv (n + 1) expNegInvGlue s) s := by
        rw [iteratedDeriv_succ]
        exact ((expNegInvGlue.contDiff.differentiable_iteratedDeriv' n) s).hasDerivAt
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd_real
    have hint : IntervalIntegrable (volterraSmoothSeed (n + 1)) volume 0 r :=
      ((Complex.continuous_ofReal.comp
        (expNegInvGlue.contDiff.continuous_iteratedDeriv' (n + 1))).intervalIntegrable 0 r)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [volterraSmoothSeed, iteratedDeriv_expNegInvGlue_zero n]
  have hu0_mem : u 0 ∈ volterraL2.algebraicCore := ⟨u, rfl, hu_step⟩
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    have hae0 : volterraSmoothSeed 0 =ᵐ[unitIccMeasure] (0 : ℝ → ℂ) := by
      filter_upwards [(memLp_volterraSmoothSeed 0).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 unitIccMeasure] with r hr1 hr0
      change (u 0 : ℝ → ℂ) r = volterraSmoothSeed 0 r at hr1
      rw [← hr1, h0]
      simpa using hr0
    have heq_Icc : Set.EqOn (volterraSmoothSeed 0) (0 : ℝ → ℂ) (Set.Icc (0 : ℝ) 1) :=
      volume.eqOn_Icc_of_ae_eq zero_ne_one hae0
        ((Complex.continuous_ofReal.comp
          (expNegInvGlue.contDiff.continuous_iteratedDeriv' 0)).continuousOn)
        continuousOn_const
    have h1 := heq_Icc (Set.right_mem_Icc.mpr zero_le_one)
    simp only [volterraSmoothSeed, iteratedDeriv_zero, Pi.zero_apply,
      Complex.ofReal_eq_zero] at h1
    exact (expNegInvGlue.pos_of_pos zero_lt_one).ne' h1
  exact ⟨⟨⟨u 0, hu0_mem⟩, 0, Subtype.coe_ne_coe.mp hu0_ne⟩⟩

end VolterraWitness

end ContinuousLinearMap
