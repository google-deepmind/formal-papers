module

public import PaperLib.Analysis.NormedSpace.DualityMap
public import PaperLib.Analysis.NormedSpace.Opial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weakly Continuous Duality Mappings and Opial Inequalities

This module develops single-valued duality mappings normalized by scalar gauge functions
$\mu : \mathbb{R} \to \mathbb{R}$, Asplund's gauge-potential subgradient inequality, sequential
weak-to-weak* continuity (`NormedSpace.IsWeakSeqContinuousDuality`), and spaces admitting a
weakly continuous duality mapping (`NormedSpace.HasWeaklyContinuousDualityMap`), following
Browder (1966), Opial (1967), Asplund (1967), Gossez--Lami Dozo (1972), and Bose (1978).

Integrating Asplund's subgradient inequality across a midpoint along a weakly convergent sequence
simultaneously yields Opial's strict `liminf` inequality (`HasOpial ℝ E`) and the Gossez--Lami Dozo
strict `limsup` inequality (`NormedSpace.HasWeaklyContinuousDualityMap.limsup_sub_lt_limsup_sub`).
We instantiate `NormedSpace.HasWeaklyContinuousDualityMap` on every real inner product space and
on every real sequence space `lp (fun _ : ι ↦ ℝ) p` (`1 < p < ⊤`) over an arbitrary index type
`ι`, and refute it on the supremum-norm product `lp (fun _ : ℕ ↦ ℝ) 2 × ℝ`.

## Main declarations

* `NormedSpace.IsGaugeFunction`, `NormedSpace.isGaugeFunction_def`,
  `NormedSpace.isGaugeFunction_iff`, `NormedSpace.isGaugeFunction_id`,
  `NormedSpace.isGaugeFunction_rpow_sub_one`: scalar gauge functions and standard power gauges.
* `NormedSpace.gaugePotential`, `NormedSpace.gaugePotential_def`,
  `NormedSpace.gaugePotential_zero`,
  `NormedSpace.IsGaugeFunction.mul_sub_le_gaugePotential_sub`,
  `NormedSpace.IsGaugeFunction.continuousOn_gaugePotential`,
  `NormedSpace.IsGaugeFunction.strictMonoOn_gaugePotential`: the gauge potential
  $\Phi_\mu(t) = \int_0^t \mu(s)\,\mathrm{d}s$ and its convexity/monotonicity calculus.
* `NormedSpace.IsGaugeDualityMap`, `NormedSpace.isGaugeDualityMap_def`,
  `NormedSpace.isGaugeDualityMap_iff`,
  `NormedSpace.isGaugeDualityMap_id_iff_forall_mem_dualitySet`,
  `NormedSpace.isGaugeDualityMap_rpow_sub_one_iff_forall_mem_dualitySetP`,
  `NormedSpace.IsGaugeDualityMap.apply_sub_le_gaugePotential_sub`: single-valued $\mu$-duality
  mappings, bridges to `TauCeti.dualitySet` and `NormedSpace.dualitySetP`, and Asplund's
  subgradient inequality.
* `NormedSpace.IsWeakSeqContinuousDuality`, `NormedSpace.isWeakSeqContinuousDuality_def`,
  `NormedSpace.isWeakSeqContinuousDuality_iff`,
  `NormedSpace.isWeakSeqContinuousDuality_iff_forall_apply`: sequential weak-to-weak* continuity
  of duality mappings.
* `NormedSpace.HasWeaklyContinuousDualityMap`, `NormedSpace.hasWeaklyContinuousDualityMap_iff`,
  `LinearIsometry.hasWeaklyContinuousDualityMap`, `Submodule.hasWeaklyContinuousDualityMap`,
  `LinearIsometryEquiv.hasWeaklyContinuousDualityMap_iff`: typeclass for spaces admitting a
  weakly continuous duality mapping and hereditary isometric transfer.
* `NormedSpace.HasWeaklyContinuousDualityMap.toHasOpial`,
  `NormedSpace.HasWeaklyContinuousDualityMap.liminf_sub_lt_liminf_sub`,
  `NormedSpace.HasWeaklyContinuousDualityMap.limsup_lt_limsup_add`,
  `NormedSpace.HasWeaklyContinuousDualityMap.limsup_sub_lt_limsup_sub`: Opial's theorem and the
  Gossez--Lami Dozo strict `limsup` inequality.
* `InnerProductSpace.toHasWeaklyContinuousDualityMap`, `NormedSpace.signedRpow`,
  `lp.signedPowerDualityMap`, `lp.signedPowerDualityMap_def`, `lp.hasWeaklyContinuousDualityMap`,
  `lp.instHasWeaklyContinuousDualityMap`,
  `NormedSpace.not_hasWeaklyContinuousDualityMap_lp_two_prod_real`: canonical Hilbert and
  $\ell^p(\iota; \mathbb{R})$ instances and negative separation witness.

## References

* Asrifa Sultana, *Weak convergence of the iterations for asymptotically $G$-nonexpansive maps
  on Banach spaces with a graph*, arXiv:2202.12728 (2022) (source licensed under CC0 1.0).
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace NormedSpace

/-! ### Gauge functions and gauge potentials -/

/-- A function `μ : ℝ → ℝ` is a **gauge function** if it is continuous and strictly increasing on
`[0, ∞)`, vanishes at `0`, and satisfies `lim_{t → ∞} μ(t) = ∞`. -/
def IsGaugeFunction (μ : ℝ → ℝ) : Prop :=
  ContinuousOn μ (Set.Ici 0) ∧ StrictMonoOn μ (Set.Ici 0) ∧ μ 0 = 0 ∧
    Filter.Tendsto μ Filter.atTop Filter.atTop

/-- Defining characterization of `NormedSpace.IsGaugeFunction`. -/
theorem isGaugeFunction_def (μ : ℝ → ℝ) :
    IsGaugeFunction μ ↔
      ContinuousOn μ (Set.Ici 0) ∧ StrictMonoOn μ (Set.Ici 0) ∧ μ 0 = 0 ∧
        Filter.Tendsto μ Filter.atTop Filter.atTop := by rfl

@[simp, grind =]
theorem isGaugeFunction_iff {μ : ℝ → ℝ} :
    IsGaugeFunction μ ↔
      ContinuousOn μ (Set.Ici 0) ∧ StrictMonoOn μ (Set.Ici 0) ∧ μ 0 = 0 ∧
        Filter.Tendsto μ Filter.atTop Filter.atTop := by rfl

/-- A gauge function is continuous on `[0, ∞)`. -/
theorem IsGaugeFunction.continuousOn {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    ContinuousOn μ (Set.Ici 0) := hμ.1

/-- A gauge function is strictly increasing on `[0, ∞)`. -/
theorem IsGaugeFunction.strictMonoOn {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    StrictMonoOn μ (Set.Ici 0) := hμ.2.1

/-- A gauge function is monotone nondecreasing on `[0, ∞)`. -/
theorem IsGaugeFunction.monotoneOn {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    MonotoneOn μ (Set.Ici 0) := hμ.strictMonoOn.monotoneOn

/-- A gauge function vanishes at `0`. -/
theorem IsGaugeFunction.map_zero {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) : μ 0 = 0 := hμ.2.2.1

/-- A gauge function tends to `+∞` at `+∞`. -/
theorem IsGaugeFunction.tendsto_atTop {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    Tendsto μ atTop atTop := hμ.2.2.2

/-- A gauge function takes strictly positive values on `(0, ∞)`. -/
theorem IsGaugeFunction.pos_of_pos {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) {t : ℝ} (ht : 0 < t) :
    0 < μ t := hμ.map_zero ▸ hμ.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

/-- A gauge function takes nonnegative values on `[0, ∞)`. -/
theorem IsGaugeFunction.nonneg_of_nonneg {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ μ t := hμ.map_zero ▸ hμ.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- The identity map `id : ℝ → ℝ` is a gauge function. -/
theorem isGaugeFunction_id : IsGaugeFunction id :=
  ⟨continuousOn_id, strictMonoOn_id, rfl, tendsto_id⟩

/-- For every `1 < p`, the power function `t ↦ t ^ (p - 1)` is a gauge function. -/
theorem isGaugeFunction_rpow_sub_one {p : ℝ} (hp : 1 < p) :
    IsGaugeFunction (fun t : ℝ ↦ t ^ (p - 1)) :=
  ⟨(continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn,
    fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha hab (by linarith),
    Real.zero_rpow (by linarith : p - 1 ≠ 0), tendsto_rpow_atTop (by linarith : 0 < p - 1)⟩

/-- The **gauge potential** $\Phi_\mu(t) = \int_0^t \mu(s)\,\mathrm{d}s$ associated with a scalar
function `μ : ℝ → ℝ`. -/
noncomputable def gaugePotential (μ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, μ s

/-- Defining interval-integral formula for `NormedSpace.gaugePotential`. -/
theorem gaugePotential_def (μ : ℝ → ℝ) (t : ℝ) :
    gaugePotential μ t = ∫ s in (0 : ℝ)..t, μ s := by rfl

/-- The gauge potential vanishes at `0`. -/
@[simp, grind =]
theorem gaugePotential_zero (μ : ℝ → ℝ) : gaugePotential μ 0 = 0 := by
  exact intervalIntegral.integral_same

private lemma intervalIntegrable_of_isGaugeFunction {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable μ MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · refine (hμ.continuousOn.mono ?_).intervalIntegrable_of_Icc hab
    exact fun s hs ↦ ha.trans (mem_Icc.mp hs).1
  · refine ((hμ.continuousOn.mono ?_).intervalIntegrable_of_Icc hba).symm
    exact fun s hs ↦ hb.trans (mem_Icc.mp hs).1

/-- Scalar subgradient inequality for the gauge potential: for any gauge function `μ` and any
`a, b ≥ 0`, `μ a * (b - a) ≤ gaugePotential μ b - gaugePotential μ a`. -/
theorem IsGaugeFunction.mul_sub_le_gaugePotential_sub {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    μ a * (b - a) ≤ gaugePotential μ b - gaugePotential μ a := by
  have hadj : gaugePotential μ b - gaugePotential μ a = ∫ s in a..b, μ s := by
    rw [gaugePotential_def, gaugePotential_def, sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_isGaugeFunction hμ le_rfl ha)
      (intervalIntegrable_of_isGaugeFunction hμ ha hb)).symm
  rw [hadj]
  rcases le_total a b with hab | hba
  · calc
      μ a * (b - a) = ∫ _ in a..b, μ a := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in a..b, μ s :=
        intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (intervalIntegrable_of_isGaugeFunction hμ ha hb) fun s hs ↦
          hμ.monotoneOn ha (ha.trans hs.1) hs.1
  · rw [intervalIntegral.integral_symm b a]
    have hupper : ∫ s in b..a, μ s ≤ (a - b) * μ a := by
      calc
        ∫ s in b..a, μ s ≤ ∫ _ in b..a, μ a :=
          intervalIntegral.integral_mono_on hba
            (intervalIntegrable_of_isGaugeFunction hμ hb ha) intervalIntegrable_const fun s hs ↦
            hμ.monotoneOn (hb.trans hs.1) ha hs.2
        _ = (a - b) * μ a := by rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith

/-- For any gauge function `μ`, its gauge potential `gaugePotential μ` is strictly increasing on
`[0, ∞)`. -/
theorem IsGaugeFunction.strictMonoOn_gaugePotential {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    StrictMonoOn (gaugePotential μ) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hm0 : 0 ≤ (a + b) / 2 := by linarith
  have hm_pos : 0 < (a + b) / 2 := by linarith
  have h1 := hμ.mul_sub_le_gaugePotential_sub ha0 hm0
  have h2 := hμ.mul_sub_le_gaugePotential_sub hm0 hb0
  have hnonneg : 0 ≤ μ a * ((a + b) / 2 - a) :=
    mul_nonneg (hμ.nonneg_of_nonneg ha0) (by linarith)
  have hpos : 0 < μ ((a + b) / 2) * (b - (a + b) / 2) :=
    mul_pos (hμ.pos_of_pos hm_pos) (by linarith)
  linarith

/-- For any gauge function `μ`, its gauge potential `gaugePotential μ` is continuous on `[0, ∞)`. -/
theorem IsGaugeFunction.continuousOn_gaugePotential {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) :
    ContinuousOn (gaugePotential μ) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hx0 : 0 ≤ x := hx
  let L : ℝ := μ (x + 1) + 1
  have hL_pos : 0 < L := by
    have := hμ.nonneg_of_nonneg (by linarith : 0 ≤ x + 1)
    dsimp [L]; linarith
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL_pos), fun y hy hdist ↦ ?_⟩
  have hy0 : 0 ≤ y := hy
  rw [Real.dist_eq] at hdist ⊢
  have hlt1 : |y - x| < 1 := hdist.trans_le (min_le_left _ _)
  have hlteps : |y - x| < ε / L := hdist.trans_le (min_le_right _ _)
  have hμx_le : μ x ≤ L := by
    have := hμ.monotoneOn hx0 (by linarith : (0 : ℝ) ≤ x + 1) (by linarith)
    dsimp [L]; linarith
  have hμy_le : μ y ≤ L := by
    have hy_le : y ≤ x + 1 := by linarith [(abs_lt.mp hlt1).2]
    have := hμ.monotoneOn hy0 (by linarith : (0 : ℝ) ≤ x + 1) hy_le
    dsimp [L]; linarith
  have hlow := hμ.mul_sub_le_gaugePotential_sub hx0 hy0
  have hhigh : gaugePotential μ y - gaugePotential μ x ≤ μ y * (y - x) := by
    linarith [hμ.mul_sub_le_gaugePotential_sub hy0 hx0]
  have habs_le : |gaugePotential μ y - gaugePotential μ x| ≤ L * |y - x| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · calc
        -(L * |y - x|) ≤ -(μ x * |y - x|) :=
          neg_le_neg (mul_le_mul_of_nonneg_right hμx_le (abs_nonneg _))
        _ ≤ μ x * (y - x) := by nlinarith [neg_abs_le (y - x), hμ.nonneg_of_nonneg hx0]
        _ ≤ gaugePotential μ y - gaugePotential μ x := hlow
    · calc
        gaugePotential μ y - gaugePotential μ x ≤ μ y * (y - x) := hhigh
        _ ≤ μ y * |y - x| := mul_le_mul_of_nonneg_left (le_abs_self _) (hμ.nonneg_of_nonneg hy0)
        _ ≤ L * |y - x| := mul_le_mul_of_nonneg_right hμy_le (abs_nonneg _)
  exact habs_le.trans_lt ((mul_lt_mul_of_pos_left hlteps hL_pos).trans_eq
    (mul_div_cancel₀ ε hL_pos.ne'))

/-- The gauge potential of a gauge function is nonnegative on `[0, ∞)`. -/
theorem IsGaugeFunction.gaugePotential_nonneg {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ gaugePotential μ t := by
  simpa using hμ.strictMonoOn_gaugePotential.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- The gauge potential of a gauge function is strictly positive on `(0, ∞)`. -/
theorem IsGaugeFunction.gaugePotential_pos {μ : ℝ → ℝ} (hμ : IsGaugeFunction μ) {t : ℝ}
    (ht : 0 < t) : 0 < gaugePotential μ t := by
  simpa using hμ.strictMonoOn_gaugePotential (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht.le ht

/-! ### Single-valued gauge duality mappings and Asplund's subgradient inequality -/

section GaugeDualityMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single-valued map `J : E → StrongDual ℝ E` is a **`μ`-duality mapping** on a real seminormed
space `E` if `J x x = ‖x‖ * μ ‖x‖` and `‖J x‖ = μ ‖x‖` for every `x : E`. -/
def IsGaugeDualityMap (μ : ℝ → ℝ) (J : E → StrongDual ℝ E) : Prop :=
  ∀ x : E, J x x = ‖x‖ * μ ‖x‖ ∧ ‖J x‖ = μ ‖x‖

/-- Defining characterization of `NormedSpace.IsGaugeDualityMap`. -/
theorem isGaugeDualityMap_def (μ : ℝ → ℝ) (J : E → StrongDual ℝ E) :
    IsGaugeDualityMap μ J ↔ ∀ x : E, J x x = ‖x‖ * μ ‖x‖ ∧ ‖J x‖ = μ ‖x‖ := by rfl

@[simp, grind =]
theorem isGaugeDualityMap_iff {μ : ℝ → ℝ} {J : E → StrongDual ℝ E} :
    IsGaugeDualityMap μ J ↔ ∀ x : E, J x x = ‖x‖ * μ ‖x‖ ∧ ‖J x‖ = μ ‖x‖ := by rfl

/-- Self-pairing identity `J x x = ‖x‖ * μ ‖x‖` for a `μ`-duality mapping. -/
theorem IsGaugeDualityMap.apply_self {μ : ℝ → ℝ} {J : E → StrongDual ℝ E}
    (hJ : IsGaugeDualityMap μ J) (x : E) : J x x = ‖x‖ * μ ‖x‖ := (hJ x).1

/-- Operator-norm identity `‖J x‖ = μ ‖x‖` for a `μ`-duality mapping. -/
theorem IsGaugeDualityMap.norm_eq {μ : ℝ → ℝ} {J : E → StrongDual ℝ E}
    (hJ : IsGaugeDualityMap μ J) (x : E) : ‖J x‖ = μ ‖x‖ := (hJ x).2

/-- Pointwise upper bound `J x y ≤ μ ‖x‖ * ‖y‖` for a `μ`-duality mapping. -/
theorem IsGaugeDualityMap.apply_le {μ : ℝ → ℝ} {J : E → StrongDual ℝ E}
    (hJ : IsGaugeDualityMap μ J) (x y : E) : J x y ≤ μ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans ((J x).le_opNorm y |>.trans_eq (by rw [hJ.norm_eq x]))

/-- Any `μ`-duality mapping with `μ 0 = 0` sends `0` to `0`. -/
theorem IsGaugeDualityMap.map_zero {μ : ℝ → ℝ} {J : E → StrongDual ℝ E}
    (hJ : IsGaugeDualityMap μ J) (hμ0 : μ 0 = 0) : J 0 = 0 := by
  have hnorm : ‖J 0‖ = 0 := by rw [hJ.norm_eq 0, norm_zero, hμ0]
  ext y
  exact norm_le_zero_iff.mp (by simpa [hnorm] using (J 0).le_opNorm y)

/-- A map `J : E → StrongDual ℝ E` is an `id`-duality mapping if and only if `J x` belongs to the
normalized duality set `TauCeti.dualitySet ℝ x` for every `x : E`. -/
theorem isGaugeDualityMap_id_iff_forall_mem_dualitySet {J : E → StrongDual ℝ E} :
    IsGaugeDualityMap id J ↔ ∀ x : E, J x ∈ TauCeti.dualitySet ℝ x := by
  rw [isGaugeDualityMap_iff]
  exact forall_congr' fun x ↦ by rw [TauCeti.mem_dualitySet_iff]; simp [sq]

/-- Every `id`-duality mapping selects elements of `TauCeti.dualitySet ℝ`. -/
theorem IsGaugeDualityMap.mem_dualitySet {J : E → StrongDual ℝ E} (hJ : IsGaugeDualityMap id J)
    (x : E) : J x ∈ TauCeti.dualitySet ℝ x :=
  isGaugeDualityMap_id_iff_forall_mem_dualitySet.mp hJ x

/-- On a smooth real seminormed space, `dualityMap ℝ` is an `id`-duality mapping. -/
theorem isGaugeDualityMap_dualityMap [IsSmoothNorm E] :
    IsGaugeDualityMap id (dualityMap ℝ (E := E)) :=
  isGaugeDualityMap_id_iff_forall_mem_dualitySet.mpr (dualityMap_mem_dualitySet ℝ)

/-- `J` is a `(· ^ (p - 1))`-duality mapping if and only if `J x` belongs to `dualitySetP p x` for
every `x : E`. -/
theorem isGaugeDualityMap_rpow_sub_one_iff_forall_mem_dualitySetP {p : ℝ}
    {J : E → StrongDual ℝ E} :
    IsGaugeDualityMap (fun t : ℝ ↦ t ^ (p - 1)) J ↔ ∀ x : E, J x ∈ dualitySetP p x := by
  rw [isGaugeDualityMap_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_dualitySetP_iff]
  exact ⟨fun ⟨hx, hn⟩ ↦ ⟨by rw [hx, hn], hn⟩, fun ⟨hx, hn⟩ ↦ ⟨by rw [hx, hn], hn⟩⟩

/-- Every `(· ^ (p - 1))`-duality mapping selects elements of `dualitySetP p`. -/
theorem IsGaugeDualityMap.mem_dualitySetP {p : ℝ} {J : E → StrongDual ℝ E}
    (hJ : IsGaugeDualityMap (fun t : ℝ ↦ t ^ (p - 1)) J) (x : E) : J x ∈ dualitySetP p x :=
  isGaugeDualityMap_rpow_sub_one_iff_forall_mem_dualitySetP.mp hJ x

/-- On a smooth real seminormed space, `dualityMapP p` is a `(· ^ (p - 1))`-duality mapping for
every `1 < p`. -/
theorem isGaugeDualityMap_dualityMapP [IsSmoothNorm E] {p : ℝ} (hp : 1 < p) :
    IsGaugeDualityMap (fun t : ℝ ↦ t ^ (p - 1)) (dualityMapP (E := E) p) :=
  isGaugeDualityMap_rpow_sub_one_iff_forall_mem_dualitySetP.mpr (dualityMapP_mem_dualitySetP hp)

/-- **Asplund's subgradient inequality**: if `μ` is a gauge function and `J` is a `μ`-duality
mapping on `E`, then `J x (z - x) ≤ gaugePotential μ ‖z‖ - gaugePotential μ ‖x‖` for all
`x, z : E`. -/
theorem IsGaugeDualityMap.apply_sub_le_gaugePotential_sub {μ : ℝ → ℝ} {J : E → StrongDual ℝ E}
    (hμ : IsGaugeFunction μ) (hJ : IsGaugeDualityMap μ J) (x z : E) :
    J x (z - x) ≤ gaugePotential μ ‖z‖ - gaugePotential μ ‖x‖ := by
  calc
    J x (z - x) = J x z - J x x := map_sub (J x) z x
    _ ≤ μ ‖x‖ * ‖z‖ - ‖x‖ * μ ‖x‖ := sub_le_sub (hJ.apply_le x z) (hJ.apply_self x).ge
    _ = μ ‖x‖ * (‖z‖ - ‖x‖) := by ring
    _ ≤ gaugePotential μ ‖z‖ - gaugePotential μ ‖x‖ :=
      hμ.mul_sub_le_gaugePotential_sub (norm_nonneg x) (norm_nonneg z)

end GaugeDualityMap

/-! ### Sequential weak-to-weak* continuity and `HasWeaklyContinuousDualityMap` -/

section WeakContinuity

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `J : E → StrongDual ℝ E` is **sequentially weak-to-weak\* continuous** if every weakly
convergent sequence `u n → x` in `WeakSpace ℝ E` is mapped to a weak\*-convergent sequence
`J (u n) → J x` in `WeakDual ℝ E`. -/
def IsWeakSeqContinuousDuality (J : E → StrongDual ℝ E) : Prop :=
  ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) Filter.atTop (nhds (toWeakSpace ℝ E x)) →
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (J (u n))) Filter.atTop
      (nhds (StrongDual.toWeakDual (J x)))

/-- Defining characterization of `NormedSpace.IsWeakSeqContinuousDuality`. -/
theorem isWeakSeqContinuousDuality_def (J : E → StrongDual ℝ E) :
    IsWeakSeqContinuousDuality J ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (J (u n))) atTop
          (𝓝 (StrongDual.toWeakDual (J x))) := by rfl

@[simp, grind =]
theorem isWeakSeqContinuousDuality_iff {J : E → StrongDual ℝ E} :
    IsWeakSeqContinuousDuality J ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (J (u n))) atTop
          (𝓝 (StrongDual.toWeakDual (J x))) := by rfl

/-- Pointwise evaluation characterization of `NormedSpace.IsWeakSeqContinuousDuality`: weak\*
convergence of `J (u n)` to `J x` is equivalent to `J (u n) y → J x y` for every `y : E`. -/
theorem isWeakSeqContinuousDuality_iff_forall_apply {J : E → StrongDual ℝ E} :
    IsWeakSeqContinuousDuality J ↔
      ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
        ∀ y : E, Tendsto (fun n ↦ J (u n) y) atTop (𝓝 (J x y)) := by
  rw [isWeakSeqContinuousDuality_iff]
  exact forall₂_congr fun _ _ ↦
    imp_congr_right fun _ ↦ WeakDual.tendsto_iff_forall_eval_tendsto

/-- Pointwise evaluation convergence from `NormedSpace.IsWeakSeqContinuousDuality`. -/
theorem IsWeakSeqContinuousDuality.tendsto_apply {J : E → StrongDual ℝ E}
    (hJ : IsWeakSeqContinuousDuality J) {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) (y : E) :
    Tendsto (fun n ↦ J (u n) y) atTop (𝓝 (J x y)) :=
  isWeakSeqContinuousDuality_iff_forall_apply.mp hJ hu y

end WeakContinuity

/-- A real seminormed space `E` **admits a weakly continuous duality mapping** if there exist a
gauge function `μ : ℝ → ℝ` and a `μ`-duality mapping `J : E → StrongDual ℝ E` that is sequentially
weak-to-weak\* continuous. -/
class HasWeaklyContinuousDualityMap (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : Prop where
  /-- Existence of a gauge function and a sequentially weak-to-weak\* continuous gauge duality
  mapping. -/
  exists_dualityMap :
    ∃ (μ : ℝ → ℝ) (J : E → StrongDual ℝ E),
      IsGaugeFunction μ ∧ IsGaugeDualityMap μ J ∧ IsWeakSeqContinuousDuality J

/-- Defining characterization of `NormedSpace.HasWeaklyContinuousDualityMap`. -/
@[grind =]
theorem hasWeaklyContinuousDualityMap_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    HasWeaklyContinuousDualityMap E ↔
      ∃ (μ : ℝ → ℝ) (J : E → StrongDual ℝ E),
        IsGaugeFunction μ ∧ IsGaugeDualityMap μ J ∧ IsWeakSeqContinuousDuality J :=
  ⟨fun h ↦ h.exists_dualityMap, fun h ↦ ⟨h⟩⟩

end NormedSpace

/-! ### Isometric and subspace permanence -/

section IsometricTransfer

namespace LinearIsometry

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- `NormedSpace.HasWeaklyContinuousDualityMap` pulls back along any real-linear isometric
embedding `f : E →ₗᵢ[ℝ] F`. -/
theorem hasWeaklyContinuousDualityMap (f : E →ₗᵢ[ℝ] F)
    [NormedSpace.HasWeaklyContinuousDualityMap F] :
    NormedSpace.HasWeaklyContinuousDualityMap E := by
  obtain ⟨μ, J, hμ, hJ, hJ_cont⟩ :=
    NormedSpace.HasWeaklyContinuousDualityMap.exists_dualityMap (E := F)
  let JE : E → StrongDual ℝ E := fun x ↦ (J (f x)).comp f.toContinuousLinearMap
  refine ⟨μ, JE, hμ, fun x ↦ ⟨?_, ?_⟩,
    NormedSpace.isWeakSeqContinuousDuality_iff_forall_apply.mpr fun u x hu y ↦ ?_⟩
  · simp only [JE, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      hJ.apply_self (f x), f.norm_map]
  · have hle : ‖JE x‖ ≤ μ ‖x‖ := by
      calc
        ‖JE x‖ ≤ ‖J (f x)‖ * ‖f.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖J (f x)‖ * 1 :=
          mul_le_mul_of_nonneg_left f.norm_toContinuousLinearMap_le (norm_nonneg _)
        _ = μ ‖x‖ := by rw [mul_one, hJ.norm_eq (f x), f.norm_map]
    refine le_antisymm hle ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · rw [← hx, hμ.map_zero]; exact norm_nonneg _
    · have hop : ‖x‖ * μ ‖x‖ ≤ ‖JE x‖ * ‖x‖ := by
        calc
          ‖x‖ * μ ‖x‖ = JE x x := by
            simp only [JE, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
              hJ.apply_self (f x), f.norm_map]
          _ ≤ ‖JE x x‖ := le_abs_self _
          _ ≤ ‖JE x‖ * ‖x‖ := (JE x).le_opNorm x
      rw [mul_comm ‖x‖] at hop
      exact le_of_mul_le_mul_right hop hx
  · have hfu : Tendsto (fun n ↦ toWeakSpace ℝ F (f (u n))) atTop (𝓝 (toWeakSpace ℝ F (f x))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
      intro g
      simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
        hu (g.comp f.toContinuousLinearMap)
    simpa only [JE, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] using
      hJ_cont.tendsto_apply hfu (f y)

end LinearIsometry

namespace Submodule

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every submodule of a real seminormed space admitting a weakly continuous duality mapping
inherits a weakly continuous duality mapping. -/
instance hasWeaklyContinuousDualityMap [NormedSpace.HasWeaklyContinuousDualityMap E]
    (M : Submodule ℝ E) : NormedSpace.HasWeaklyContinuousDualityMap M :=
  M.subtypeₗᵢ.hasWeaklyContinuousDualityMap

end Submodule

namespace LinearIsometryEquiv

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Existence of a weakly continuous duality mapping is invariant under real-linear isometric
equivalence. -/
theorem hasWeaklyContinuousDualityMap_iff (e : E ≃ₗᵢ[ℝ] F) :
    NormedSpace.HasWeaklyContinuousDualityMap E ↔ NormedSpace.HasWeaklyContinuousDualityMap F :=
  ⟨fun _ ↦ e.symm.toLinearIsometry.hasWeaklyContinuousDualityMap,
    fun _ ↦ e.toLinearIsometry.hasWeaklyContinuousDualityMap⟩

end LinearIsometryEquiv

end IsometricTransfer

/-! ### Opial's theorem and the Gossez--Lami Dozo strict `limsup` inequality -/

namespace NormedSpace

section OpialAndLimsup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasWeaklyContinuousDualityMap E]

private lemma liminf_and_limsup_lt_of_weak_null {u : ℕ → E} {v : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0))) (hv : v ≠ 0) :
    liminf (fun n ↦ ‖u n‖) atTop < liminf (fun n ↦ ‖u n + v‖) atTop ∧
      limsup (fun n ↦ ‖u n‖) atTop < limsup (fun n ↦ ‖u n + v‖) atTop := by
  obtain ⟨μ, J, hμ, hJ, hJ_cont⟩ := HasWeaklyContinuousDualityMap.exists_dualityMap (E := E)
  let h : E := (2 : ℝ)⁻¹ • v
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero two_ne_zero) hv)
  let η : ℝ := ‖h‖ * μ ‖h‖
  have hη_pos : 0 < η := mul_pos hh_pos (hμ.pos_of_pos hh_pos)
  have hv2 : v = h + h := by
    dsimp [h]
    rw [← add_smul]
    norm_num
  have htel (n : ℕ) :
      J (u n) h + J (u n + h) h ≤ gaugePotential μ ‖u n + v‖ - gaugePotential μ ‖u n‖ := by
    have hstep1 := hJ.apply_sub_le_gaugePotential_sub hμ (u n) (u n + h)
    have hstep2 := hJ.apply_sub_le_gaugePotential_sub hμ (u n + h) (u n + v)
    have hsub2 : u n + v - (u n + h) = h := by rw [hv2, ← add_assoc, add_sub_cancel_left]
    rw [add_sub_cancel_left] at hstep1; rw [hsub2] at hstep2; linarith
  have hu_shift : Tendsto (fun n ↦ toWeakSpace ℝ E (u n + h)) atTop (𝓝 (toWeakSpace ℝ E h)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro f
    simpa only [map_add, map_zero, zero_add] using (hu f).add (tendsto_const_nhds (x := f h))
  have hlim1 : Tendsto (fun n ↦ J (u n) h) atTop (𝓝 0) := by
    simpa only [hJ.map_zero hμ.map_zero, zero_apply] using hJ_cont.tendsto_apply hu h
  have hlim2 : Tendsto (fun n ↦ J (u n + h) h) atTop (𝓝 η) := by
    simpa only [hJ.apply_self h] using hJ_cont.tendsto_apply hu_shift h
  have hlim_sum : Tendsto (fun n ↦ J (u n) h + J (u n + h) h) atTop (𝓝 η) := by
    simpa only [zero_add] using hlim1.add hlim2
  have hev : ∀ᶠ n in atTop, gaugePotential μ ‖u n‖ + η / 2 ≤ gaugePotential μ ‖u n + v‖ := by
    filter_upwards [hlim_sum.eventually (Ioi_mem_nhds (half_lt_self hη_pos))] with n hn
    linarith [htel n]
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  let B : ℝ := max C 0
  have hun_le (n : ℕ) : ‖u n‖ ≤ B := (hC (u n) (mem_range_self n)).trans (le_max_left C 0)
  have hunv_le (n : ℕ) : ‖u n + v‖ ≤ B + ‖v‖ :=
    (norm_add_le (u n) v).trans (add_le_add (hun_le n) le_rfl)
  let Φ : ℝ → ℝ := fun t ↦ gaugePotential μ (max 0 t)
  have hΦ_mono : Monotone Φ := fun a b hab ↦
    hμ.strictMonoOn_gaugePotential.monotoneOn (le_max_left 0 a) (le_max_left 0 b)
      (max_le_max_left 0 hab)
  have hΦ_cont : Continuous Φ :=
    hμ.continuousOn_gaugePotential.comp_continuous (continuous_const.max continuous_id)
      fun t ↦ le_max_left 0 t
  have hΦ_nonneg {t : ℝ} (ht : 0 ≤ t) : Φ t = gaugePotential μ t := by simp [Φ, max_eq_right ht]
  have hu_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n‖) :=
    isBoundedUnder_of ⟨B, hun_le⟩
  have hu_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have huv_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖u n + v‖) :=
    isBoundedUnder_of ⟨B + ‖v‖, hunv_le⟩
  have huv_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u n + v‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hΦu_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Φ ‖u n‖) :=
    isBoundedUnder_of ⟨Φ B, fun n ↦ hΦ_mono (hun_le n)⟩
  have hΦu_nonneg (n : ℕ) : 0 ≤ Φ ‖u n‖ :=
    hΦ_nonneg (norm_nonneg (u n)) ▸ hμ.gaugePotential_nonneg (norm_nonneg (u n))
  have hΦu_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ Φ ‖u n‖) :=
    isBoundedUnder_of ⟨0, hΦu_nonneg⟩
  have hΦu_shift_bdd_below : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ Φ ‖u n‖ + η / 2) :=
    isBoundedUnder_of ⟨0 + η / 2, fun n ↦ add_le_add (hΦu_nonneg n) le_rfl⟩
  have hΦuv_bdd_above : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Φ ‖u n + v‖) :=
    isBoundedUnder_of ⟨Φ (B + ‖v‖), fun n ↦ hΦ_mono (hunv_le n)⟩
  have hev_Φ : ∀ᶠ n in atTop, Φ ‖u n‖ + η / 2 ≤ Φ ‖u n + v‖ :=
    hev.mono fun _ hn ↦ by simpa only [hΦ_nonneg (norm_nonneg _)] using hn
  have hL0 : 0 ≤ liminf (fun n ↦ ‖u n‖) atTop :=
    le_liminf_of_le hu_bdd_above.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hL1 : 0 ≤ liminf (fun n ↦ ‖u n + v‖) atTop :=
    le_liminf_of_le huv_bdd_above.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hS0 : 0 ≤ limsup (fun n ↦ ‖u n‖) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _) hu_bdd_above
  have hS1 : 0 ≤ limsup (fun n ↦ ‖u n + v‖) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ norm_nonneg _) huv_bdd_above
  constructor
  · have hmap0 := hΦ_mono.map_liminf_of_continuousAt (fun n ↦ ‖u n‖) hΦ_cont.continuousAt
      hu_bdd_above.isCoboundedUnder_ge hu_bdd_below
    have hmap1 := hΦ_mono.map_liminf_of_continuousAt (fun n ↦ ‖u n + v‖) hΦ_cont.continuousAt
      huv_bdd_above.isCoboundedUnder_ge huv_bdd_below
    have hadd := liminf_add_const atTop (fun n ↦ Φ ‖u n‖) (η / 2)
      hΦu_bdd_above.isCoboundedUnder_ge hΦu_bdd_below
    have hcmp := liminf_le_liminf hev_Φ hΦu_shift_bdd_below hΦuv_bdd_above.isCoboundedUnder_ge
    have hlt_Φ : Φ (liminf (fun n ↦ ‖u n‖) atTop) < Φ (liminf (fun n ↦ ‖u n + v‖) atTop) := by
      simp only [Function.comp_def] at hmap0 hmap1; linarith
    rw [hΦ_nonneg hL0, hΦ_nonneg hL1] at hlt_Φ
    by_contra hge; push Not at hge
    exact lt_irrefl _ (hlt_Φ.trans_le (hμ.strictMonoOn_gaugePotential.monotoneOn hL1 hL0 hge))
  · have hmap0 := hΦ_mono.map_limsup_of_continuousAt (fun n ↦ ‖u n‖) hΦ_cont.continuousAt
      hu_bdd_above hu_bdd_below.isCoboundedUnder_le
    have hmap1 := hΦ_mono.map_limsup_of_continuousAt (fun n ↦ ‖u n + v‖) hΦ_cont.continuousAt
      huv_bdd_above huv_bdd_below.isCoboundedUnder_le
    have hadd := limsup_add_const atTop (fun n ↦ Φ ‖u n‖) (η / 2)
      hΦu_bdd_above hΦu_bdd_below.isCoboundedUnder_le
    have hcmp := limsup_le_limsup hev_Φ hΦu_shift_bdd_below.isCoboundedUnder_le hΦuv_bdd_above
    have hlt_Φ : Φ (limsup (fun n ↦ ‖u n‖) atTop) < Φ (limsup (fun n ↦ ‖u n + v‖) atTop) := by
      simp only [Function.comp_def] at hmap0 hmap1; linarith
    rw [hΦ_nonneg hS0, hΦ_nonneg hS1] at hlt_Φ
    by_contra hge; push Not at hge
    exact lt_irrefl _ (hlt_Φ.trans_le (hμ.strictMonoOn_gaugePotential.monotoneOn hS1 hS0 hge))

/-- **Opial's theorem** (Browder, 1966; Opial, 1967): every real normed space admitting a weakly
continuous duality mapping satisfies `HasOpial ℝ E`. -/
instance (priority := 100) HasWeaklyContinuousDualityMap.toHasOpial : HasOpial ℝ E where
  liminf_lt_liminf_add _ _ hu hy := (liminf_and_limsup_lt_of_weak_null hu hy).1

/-- Shifted Opial `liminf` inequality on a real normed space admitting a weakly continuous duality
mapping: if `u n` converges weakly to `x₀` and `y ≠ x₀`, then
`liminf (fun n ↦ ‖u n - x₀‖) atTop < liminf (fun n ↦ ‖u n - y‖) atTop`. -/
theorem HasWeaklyContinuousDualityMap.liminf_sub_lt_liminf_sub {u : ℕ → E} {x₀ y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x₀)))
    (hy : y ≠ x₀) :
    liminf (fun n ↦ ‖u n - x₀‖) atTop < liminf (fun n ↦ ‖u n - y‖) atTop :=
  HasOpialShifted.liminf_sub_lt_liminf_sub hu hy

/-- **Gossez--Lami Dozo strict `limsup` inequality** at `0` (Gossez--Lami Dozo, 1972; Bose, 1978):
if `u n` converges weakly to `0` and `y ≠ 0`, then
`limsup (fun n ↦ ‖u n‖) atTop < limsup (fun n ↦ ‖u n + y‖) atTop`. -/
theorem HasWeaklyContinuousDualityMap.limsup_lt_limsup_add {u : ℕ → E} {y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E 0)))
    (hy : y ≠ 0) :
    limsup (fun n ↦ ‖u n‖) atTop < limsup (fun n ↦ ‖u n + y‖) atTop :=
  (liminf_and_limsup_lt_of_weak_null hu hy).2

/-- **Gossez--Lami Dozo strict `limsup` inequality** (Gossez--Lami Dozo, 1972; Bose, 1978): in a
real normed space admitting a weakly continuous duality mapping, if `u n` converges weakly to `x₀`
and `y ≠ x₀`, then `limsup (fun n ↦ ‖u n - x₀‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop`. -/
theorem HasWeaklyContinuousDualityMap.limsup_sub_lt_limsup_sub {u : ℕ → E} {x₀ y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x₀)))
    (hy : y ≠ x₀) :
    limsup (fun n ↦ ‖u n - x₀‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop := by
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ E (u n - x₀)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
    intro f
    simpa only [map_sub, sub_self, map_zero] using (hu f).sub (tendsto_const_nhds (x := f x₀))
  simpa only [sub_add_sub_cancel] using
    HasWeaklyContinuousDualityMap.limsup_lt_limsup_add hw (sub_ne_zero.mpr hy.symm)

end OpialAndLimsup

end NormedSpace

/-! ### Inner product spaces -/

namespace InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, the canonical Riesz pairing `InnerProductSpace.toDualMap ℝ E` is
an `id`-duality mapping. -/
theorem isGaugeDualityMap_toDualMap :
    NormedSpace.IsGaugeDualityMap id (InnerProductSpace.toDualMap ℝ E) := fun x ↦
  ⟨by simp [toDualMap_apply_apply, sq], (toDualMap ℝ E).norm_map x⟩

/-- On a real inner product space, `InnerProductSpace.toDualMap ℝ E` is sequentially weak-to-weak\*
continuous. -/
theorem isWeakSeqContinuousDuality_toDualMap :
    NormedSpace.IsWeakSeqContinuousDuality (InnerProductSpace.toDualMap ℝ E) := by
  rw [NormedSpace.isWeakSeqContinuousDuality_iff_forall_apply]
  intro u x hu y
  simpa only [toDualMap_apply_apply, real_inner_comm] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (InnerProductSpace.toDualMap ℝ E y)

/-- Every real inner product space admits a weakly continuous duality mapping with linear gauge
`μ = id` and Riesz pairing `InnerProductSpace.toDualMap ℝ E`. -/
instance (priority := 100) toHasWeaklyContinuousDualityMap :
    NormedSpace.HasWeaklyContinuousDualityMap E :=
  ⟨id, InnerProductSpace.toDualMap ℝ E, NormedSpace.isGaugeFunction_id,
    isGaugeDualityMap_toDualMap, isWeakSeqContinuousDuality_toDualMap⟩

end InnerProductSpace

/-! ### Signed real powers and sequence spaces `lp (fun _ : ι ↦ ℝ) p` (`1 < p < ⊤`) -/

namespace NormedSpace

/-- The odd **signed real power** $\psi_r(t) = \mathrm{sgn}(t)\,|t|^r$, defined by `t ^ r` for
`0 ≤ t` and `-((-t) ^ r)` for `t < 0`. -/
noncomputable def signedRpow (r t : ℝ) : ℝ := if 0 ≤ t then t ^ r else -((-t) ^ r)

/-- Defining formula for `NormedSpace.signedRpow`. -/
theorem signedRpow_def (r t : ℝ) :
    signedRpow r t = if 0 ≤ t then t ^ r else -((-t) ^ r) := by rfl

/-- Evaluation of `NormedSpace.signedRpow` on `[0, ∞)`. -/
theorem signedRpow_of_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : signedRpow r t = t ^ r := by
  simp [signedRpow_def, ht]

/-- Evaluation of `NormedSpace.signedRpow` on `(-∞, 0)`. -/
theorem signedRpow_of_neg (r : ℝ) {t : ℝ} (ht : t < 0) : signedRpow r t = -((-t) ^ r) := by
  simp [signedRpow_def, not_le.mpr ht]

@[simp, grind =]
theorem signedRpow_zero {r : ℝ} (hr : 0 < r) : signedRpow r 0 = 0 := by
  simp [signedRpow_def, Real.zero_rpow hr.ne']

@[simp, grind =]
theorem abs_signedRpow (r t : ℝ) : |signedRpow r t| = |t| ^ r := by
  by_cases ht : 0 ≤ t
  · rw [signedRpow_of_nonneg r ht, abs_of_nonneg ht, abs_of_nonneg (Real.rpow_nonneg ht r)]
  · have ht_neg : t < 0 := lt_of_not_ge ht
    rw [signedRpow_of_neg r ht_neg, abs_neg, abs_of_neg ht_neg,
      abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr ht_neg).le r)]

/-- For `0 < p`, multiplying `signedRpow (p - 1) t` by `t` yields `|t| ^ p`. -/
theorem signedRpow_mul_self {p : ℝ} (hp : 0 < p) (t : ℝ) :
    signedRpow (p - 1) t * t = |t| ^ p := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hnt : 0 < -t := neg_pos.mpr ht
    rw [signedRpow_of_neg (p - 1) ht, abs_of_neg ht]
    calc
      -((-t) ^ (p - 1)) * t = (-t) ^ (p - 1) * (-t) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ = (-t) ^ (p - 1 + 1) := (Real.rpow_add hnt (p - 1) 1).symm
      _ = (-t) ^ p := by ring_nf
  · by_cases hp1 : p - 1 = 0 <;> simp [signedRpow_def, hp1, Real.zero_rpow hp.ne']
  · rw [signedRpow_of_nonneg (p - 1) ht.le, abs_of_pos ht]
    calc
      t ^ (p - 1) * t = t ^ (p - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = t ^ (p - 1 + 1) := (Real.rpow_add ht (p - 1) 1).symm
      _ = t ^ p := by ring_nf

/-- For `0 < r`, `signedRpow r : ℝ → ℝ` is continuous everywhere. -/
theorem continuous_signedRpow {r : ℝ} (hr : 0 < r) : Continuous (signedRpow r) := by
  have h1 : Continuous (fun t : ℝ ↦ -((-t) ^ r)) :=
    (continuous_neg.rpow_const fun _ ↦ Or.inr hr.le).neg
  have h2 : Continuous (fun t : ℝ ↦ t ^ r) := continuous_id.rpow_const fun _ ↦ Or.inr hr.le
  refine continuous_if_le continuous_const continuous_id h2.continuousOn h1.continuousOn
    fun t ht ↦ ?_
  have ht0 : (0 : ℝ) = t := by simpa [frontier_Ici] using ht
  subst ht0
  simp [Real.zero_rpow hr.ne']

end NormedSpace

namespace ENNReal

/-- `1 < p` implies `1 ≤ p` as a `Fact` instance on `ℝ≥0∞`, allowing `lp` normed-space instances
to synthesize directly under `[Fact (1 < p)]`. -/
instance (priority := 100) fact_one_le_of_fact_one_lt {p : ℝ≥0∞} [hp : Fact (1 < p)] :
    Fact (1 ≤ p) := ⟨hp.out.le⟩

end ENNReal

namespace lp

section WeakDualityLp

variable {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memℓp_signedRpow_conjExponent (hp₁ : 1 < p) (hp : p ≠ ⊤)
    (x : lp (fun _ : ι ↦ ℝ) p) :
    Memℓp (fun i ↦ NormedSpace.signedRpow (p.toReal - 1) (x i)) p.conjExponent := by
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp₁).ne
  have hreal : q.toReal.HolderConjugate p.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_ne_top hp
  have hterm (i : ι) :
      ‖NormedSpace.signedRpow (p.toReal - 1) (x i)‖ ^ q.toReal = ‖x i‖ ^ p.toReal := by
    rw [Real.norm_eq_abs, NormedSpace.abs_signedRpow, ← Real.rpow_mul (abs_nonneg _),
      hreal.symm.sub_one_mul_conj, Real.norm_eq_abs]
  exact memℓp_gen (((lp.memℓp x).summable hreal.symm.pos).congr fun i ↦ (hterm i).symm)

/-- The coordinatewise **signed-power duality map** on `lp (fun _ : ι ↦ ℝ) p` (`1 < p < ⊤`),
sending `x` to the continuous linear functional `y ↦ ∑' i, signedRpow (p.toReal - 1) (x i) * y i`
via `lp.dualEquiv`. -/
noncomputable def signedPowerDualityMap (hp₁ : 1 < p) (hp : p ≠ ⊤)
    (x : lp (fun _ : ι ↦ ℝ) p) : StrongDual ℝ (lp (fun _ : ι ↦ ℝ) p) :=
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  lp.dualEquiv ℝ ι p.conjExponent p hp
    ⟨fun i ↦ NormedSpace.signedRpow (p.toReal - 1) (x i),
      memℓp_signedRpow_conjExponent hp₁ hp x⟩

/-- Defining characterization of `lp.signedPowerDualityMap` via scalar series pairing. -/
theorem signedPowerDualityMap_def (hp₁ : 1 < p) (hp : p ≠ ⊤) (x y : lp (fun _ : ι ↦ ℝ) p) :
    signedPowerDualityMap hp₁ hp x y =
      ∑' i, NormedSpace.signedRpow (p.toReal - 1) (x i) * y i := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le p.conjExponent p⟩
  exact lp.dualEquiv_apply hp _ y

@[simp, grind =]
theorem signedPowerDualityMap_apply (hp₁ : 1 < p) (hp : p ≠ ⊤) (x y : lp (fun _ : ι ↦ ℝ) p) :
    signedPowerDualityMap hp₁ hp x y =
      ∑' i, NormedSpace.signedRpow (p.toReal - 1) (x i) * y i :=
  signedPowerDualityMap_def hp₁ hp x y

/-- For `1 < p < ⊤`, `lp.signedPowerDualityMap hp₁ hp` is a `(· ^ (p.toReal - 1))`-duality
mapping on `lp (fun _ : ι ↦ ℝ) p`. -/
theorem isGaugeDualityMap_signedPowerDualityMap (hp₁ : 1 < p) (hp : p ≠ ⊤) :
    NormedSpace.IsGaugeDualityMap (fun t : ℝ ↦ t ^ (p.toReal - 1))
      (signedPowerDualityMap (ι := ι) hp₁ hp) := by
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp₁).ne
  have hreal : q.toReal.HolderConjugate p.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_ne_top hp
  have hp_pos : 0 < p.toReal := hreal.symm.pos
  have hq_pos : 0 < q.toReal := hreal.pos
  have hmul : (p.toReal - 1) * q.toReal = p.toReal := hreal.symm.sub_one_mul_conj
  intro x
  let a : lp (fun _ : ι ↦ ℝ) q :=
    ⟨fun i ↦ NormedSpace.signedRpow (p.toReal - 1) (x i),
      memℓp_signedRpow_conjExponent hp₁ hp x⟩
  have ha_pow : ‖a‖ ^ q.toReal = ‖x‖ ^ p.toReal := by
    rw [lp.norm_rpow_eq_tsum hq_pos a, lp.norm_rpow_eq_tsum hp_pos x]
    refine tsum_congr fun i ↦ ?_
    change ‖NormedSpace.signedRpow (p.toReal - 1) (x i)‖ ^ q.toReal = ‖x i‖ ^ p.toReal
    rw [Real.norm_eq_abs, NormedSpace.abs_signedRpow, ← Real.rpow_mul (abs_nonneg _), hmul,
      Real.norm_eq_abs]
  have hnorm_a : ‖a‖ = ‖x‖ ^ (p.toReal - 1) := by
    refine Real.rpow_left_injOn hq_pos.ne' (norm_nonneg a)
      (Real.rpow_nonneg (norm_nonneg x) _) ?_
    dsimp only
    rw [ha_pow, ← Real.rpow_mul (norm_nonneg x), hmul]
  constructor
  · rw [signedPowerDualityMap_apply]
    have hself :
        ∑' i, NormedSpace.signedRpow (p.toReal - 1) (x i) * x i =
          ∑' i, ‖x i‖ ^ p.toReal :=
      tsum_congr fun i ↦ by rw [NormedSpace.signedRpow_mul_self hp_pos, Real.norm_eq_abs]
    rw [hself, ← lp.norm_rpow_eq_tsum hp_pos x]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0, zero_mul, Real.zero_rpow hp_pos.ne']
    · calc
        ‖x‖ ^ p.toReal = ‖x‖ ^ (1 + (p.toReal - 1)) := by ring_nf
        _ = ‖x‖ ^ (1 : ℝ) * ‖x‖ ^ (p.toReal - 1) := Real.rpow_add hx_pos 1 (p.toReal - 1)
        _ = ‖x‖ * ‖x‖ ^ (p.toReal - 1) := by rw [Real.rpow_one]
  · change ‖lp.dualEquiv ℝ ι q p hp a‖ = ‖x‖ ^ (p.toReal - 1)
    rw [(lp.dualEquiv ℝ ι q p hp).norm_map a, hnorm_a]

private lemma tendsto_finset_sum_aux {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `1 < p < ⊤`, `lp.signedPowerDualityMap hp₁ hp` is sequentially weak-to-weak\* continuous
on `lp (fun _ : ι ↦ ℝ) p` for any index set `ι` (Browder, 1966; Bose, 1978). -/
theorem isWeakSeqContinuousDuality_signedPowerDualityMap (hp₁ : 1 < p) (hp : p ≠ ⊤) :
    NormedSpace.IsWeakSeqContinuousDuality (signedPowerDualityMap (ι := ι) hp₁ hp) := by
  classical
  let q : ℝ≥0∞ := p.conjExponent
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp₁).ne
  have hreal : q.toReal.HolderConjugate p.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_ne_top hp
  have hr_pos : 0 < p.toReal - 1 := by linarith [hreal.symm.lt]
  have hJ_gauge := isGaugeDualityMap_signedPowerDualityMap (ι := ι) hp₁ hp
  let J := signedPowerDualityMap (ι := ι) hp₁ hp
  rw [NormedSpace.isWeakSeqContinuousDuality_iff_forall_apply]
  intro u x hu y
  have hcoord (i : ι) : Tendsto (fun n ↦ u n i) atTop (𝓝 (x i)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu
      (lp.evalCLM ℝ (fun _ : ι ↦ ℝ) p i)
  have hψ_coord (i : ι) :
      Tendsto (fun n ↦ NormedSpace.signedRpow (p.toReal - 1) (u n i)) atTop
        (𝓝 (NormedSpace.signedRpow (p.toReal - 1) (x i))) :=
    ((NormedSpace.continuous_signedRpow hr_pos).tendsto (x i)).comp (hcoord i)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  let K : ℝ := max (max C ‖x‖) 0
  let M : ℝ := K ^ (p.toReal - 1) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ K := le_max_right _ _
    dsimp [M]; positivity
  have hJ_bound {z : lp (fun _ : ι ↦ ℝ) p} (hz : ‖z‖ ≤ K) : ‖J z‖ ≤ M := by
    have hrp := Real.rpow_le_rpow (norm_nonneg z) hz hr_pos.le
    dsimp [M]; linarith [hJ_gauge.norm_eq z]
  have hJu_le (n : ℕ) : ‖J (u n)‖ ≤ M :=
    hJ_bound ((hC (u n) (mem_range_self n)).trans ((le_max_left C ‖x‖).trans (le_max_left _ 0)))
  have hJx_le : ‖J x‖ ≤ M := hJ_bound ((le_max_right C ‖x‖).trans (le_max_left _ 0))
  have hJ_single (z : lp (fun _ : ι ↦ ℝ) p) (i : ι) (c : ℝ) :
      J z (lp.single p i c) = NormedSpace.signedRpow (p.toReal - 1) (z i) * c :=
    lp.dualEquiv_apply_single hp
      ⟨fun j ↦ NormedSpace.signedRpow (p.toReal - 1) (z j),
        memℓp_signedRpow_conjExponent hp₁ hp z⟩ i c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_atTop.mp (lp.hasSum_single hp y)) (ε / (3 * M))
    (div_pos hε (by positivity))
  let ys : lp (fun _ : ι ↦ ℝ) p := ∑ i ∈ s, lp.single p i (y i)
  have hys_dist : ‖ys - y‖ < ε / (3 * M) := by simpa only [ys, dist_eq_norm] using hs s le_rfl
  have hys_dist' : ‖y - ys‖ < ε / (3 * M) := by rwa [norm_sub_rev]
  have hfin_lim : Tendsto (fun n ↦ J (u n) ys) atTop (𝓝 (J x ys)) := by
    have hfun (z : lp (fun _ : ι ↦ ℝ) p) :
        J z ys = ∑ i ∈ s, NormedSpace.signedRpow (p.toReal - 1) (z i) * y i := by
      simp only [ys, map_sum, hJ_single]
    simp_rw [hfun]
    exact tendsto_finset_sum_aux s fun i _ ↦ (hψ_coord i).mul tendsto_const_nhds
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfin_lim (ε / 3) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hmid : |J (u n) ys - J x ys| < ε / 3 := by simpa only [Real.dist_eq] using hN n hn
  have htail {f : StrongDual ℝ (lp (fun _ : ι ↦ ℝ) p)} {w : lp (fun _ : ι ↦ ℝ) p}
      (hf : ‖f‖ ≤ M) (hw : ‖w‖ < ε / (3 * M)) : |f w| < ε / 3 := by
    calc
      |f w| = ‖f w‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖w‖ := f.le_opNorm w
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hw hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have htail1 : |J (u n) (y - ys)| < ε / 3 := htail (hJu_le n) hys_dist'
  have htail2 : |J x (ys - y)| < ε / 3 := htail hJx_le hys_dist
  have hsplit : J (u n) y - J x y = J (u n) (y - ys) + (J (u n) ys - J x ys) + J x (ys - y) := by
    rw [map_sub, map_sub]; ring
  calc
    |J (u n) y - J x y|
      = |J (u n) (y - ys) + (J (u n) ys - J x ys) + J x (ys - y)| := by rw [hsplit]
    _ ≤ |J (u n) (y - ys) + (J (u n) ys - J x ys)| + |J x (ys - y)| := abs_add_le _ _
    _ ≤ |J (u n) (y - ys)| + |J (u n) ys - J x ys| + |J x (ys - y)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- For any index set `ι` and any exponent `1 < p < ⊤`, the real sequence space
`lp (fun _ : ι ↦ ℝ) p` admits a weakly continuous duality mapping. -/
theorem hasWeaklyContinuousDualityMap (hp₁ : 1 < p) (hp : p ≠ ⊤) :
    NormedSpace.HasWeaklyContinuousDualityMap (lp (fun _ : ι ↦ ℝ) p) := by
  let q : ℝ≥0∞ := p.conjExponent
  have hq_ne_top : q ≠ ⊤ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).mpr hp₁).ne
  have hreal : q.toReal.HolderConjugate p.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hq_ne_top hp
  exact ⟨fun t : ℝ ↦ t ^ (p.toReal - 1), signedPowerDualityMap hp₁ hp,
    NormedSpace.isGaugeFunction_rpow_sub_one hreal.symm.lt,
    isGaugeDualityMap_signedPowerDualityMap hp₁ hp,
    isWeakSeqContinuousDuality_signedPowerDualityMap hp₁ hp⟩

end WeakDualityLp

/-- Typeclass instance witnessing that `lp (fun _ : ι ↦ ℝ) p` admits a weakly continuous duality
mapping whenever `1 < p < ⊤`. -/
instance instHasWeaklyContinuousDualityMap {ι : Type*} {p : ℝ≥0∞} [Fact (1 < p)] [Fact (p < ⊤)] :
    NormedSpace.HasWeaklyContinuousDualityMap (lp (fun _ : ι ↦ ℝ) p) :=
  hasWeaklyContinuousDualityMap (Fact.out : 1 < p) (Fact.out : p < ⊤).ne

end lp

/-! ### Non-vacuity and negative separation witnesses -/

namespace NormedSpace

/-- Positive non-vacuity witness on `ℝ`: the real line admits a weakly continuous duality
mapping. -/
theorem hasWeaklyContinuousDualityMap_real : HasWeaklyContinuousDualityMap ℝ :=
  inferInstance

/-- Positive infinite-dimensional witness: `lp (fun _ : ι ↦ ℝ) 2` admits a weakly continuous
duality mapping for every index set `ι`. -/
theorem hasWeaklyContinuousDualityMap_lp_two (ι : Type*) :
    HasWeaklyContinuousDualityMap (lp (fun _ : ι ↦ ℝ) 2) :=
  lp.hasWeaklyContinuousDualityMap ENNReal.one_lt_two (by simp)

/-- **Failure on `ℓ²(ℕ; ℝ) × ℝ` with the supremum norm**: the Banach product
`lp (fun _ : ℕ ↦ ℝ) 2 × ℝ` does not admit a weakly continuous duality mapping, because it fails
Opial's property (`NormedSpace.not_hasOpial_lp_two_prod_real`). -/
theorem not_hasWeaklyContinuousDualityMap_lp_two_prod_real :
    ¬ HasWeaklyContinuousDualityMap (lp (fun _ : ℕ ↦ ℝ) 2 × ℝ) :=
  fun h ↦ not_hasOpial_lp_two_prod_real h.toHasOpial

end NormedSpace
