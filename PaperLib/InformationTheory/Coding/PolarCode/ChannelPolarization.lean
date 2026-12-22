module

public import PaperLib.InformationTheory.ChannelCapacity.Degradation
public import PaperLib.InformationTheory.Coding.PolarCode.PartialOrder

import Mathlib.Analysis.MeanInequalities
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arıkan's Channel Polarization Transforms and Single-Step Extremal Bounds

This module defines Arıkan's one-step binary polarization channels `polarUpChannel` ($W^0 = W^-$)
and `polarDownChannel` ($W^1 = W^+$) together with multi-step synthesized channels
`polarChannel W α` along paths `α : List Bool` over `PolarOutput Y α`, proves BMSC preservation,
path-concatenation equivalence, stochastic-degradation monotonicity, universal one- and two-step
degradations ($W^0 \preceq W^1$, $W^{01} \preceq W^{10}$), middle-string degradation invariance,
and soundness of `InformationTheory.PolarChannelLE`, and establishes the extremal Bhattacharyya
and bit-error probability inequalities for one-step polarization under standard Lean axioms.

## Main declarations

* `InformationTheory.polarUpChannel`, `InformationTheory.polarUpChannel_apply`,
  `InformationTheory.toReal_polarUpChannel_apply`, `InformationTheory.polarDownChannel`,
  `InformationTheory.polarDownChannel_apply`, `InformationTheory.toReal_polarDownChannel_apply`:
  one-step up ($W^0$) and down ($W^1$) Arıkan polarization channels on
  `DiscreteChannel (ZMod 2) Y`.
* `InformationTheory.PolarOutput`, `InformationTheory.instFintypePolarOutput`,
  `InformationTheory.polarChannel`, `InformationTheory.polarChannel_nil`,
  `InformationTheory.polarChannel_cons_false`, `InformationTheory.polarChannel_cons_true`,
  `InformationTheory.polarOutputAppendEquiv`, `InformationTheory.polarChannel_append_map`,
  `InformationTheory.polarChannel_append_equiv`:
  multi-step polarization output alphabets, synthesized channels $W^\alpha$, and recursive path
  concatenation laws.
* `InformationTheory.isBMSC_polarUpChannel`, `InformationTheory.isBMSC_polarDownChannel`,
  `InformationTheory.isBMSC_polarChannel`:
  closure of `IsBMSC` under one-step and multi-step polarization transforms.
* `InformationTheory.polarUpChannel_degraded`, `InformationTheory.polarDownChannel_degraded`,
  `InformationTheory.polarChannel_degraded_mono`,
  `InformationTheory.polarUpChannel_degraded_polarDownChannel`,
  `InformationTheory.polarUpDown_degraded_polarDownUp`,
  `InformationTheory.polarChannel_degraded_insert_middle`, `InformationTheory.polarFinToPath`,
  `InformationTheory.polarPathToFin`, `InformationTheory.polarChannel_degraded_of_polarChannelLE`:
  monotonicity under stochastic degradation, universal degradations $W^0 \preceq W^1$ and
  $W^{01} \preceq W^{10}$, middle-string preservation, and channel-degradation soundness of the
  universal polar partial order `PolarChannelLE`.
* `InformationTheory.bhattacharyyaCoeff_polarDownChannel`,
  `InformationTheory.bhattacharyyaCoeff_polarUpChannel_le`,
  `InformationTheory.polarBhattacharyyaLower`,
  `InformationTheory.polarBhattacharyyaLower_le_polarUpChannel`:
  exact Bhattacharyya equality $Z(W^1) = Z(W)^2$ and extremal bounds
  $Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0) \le 2Z(W) - Z(W)^2$.
* `InformationTheory.binaryErrorProb_polarUpChannel`,
  `InformationTheory.two_mul_binaryErrorProb_le_bhattacharyyaCoeff`,
  `InformationTheory.one_sub_sqrt_le_two_mul_binaryErrorProb`,
  `InformationTheory.binaryErrorProb_polarDownChannel_ge`,
  `InformationTheory.binaryErrorProb_polarDownChannel_le`,
  `InformationTheory.binaryErrorProb_polarDownChannel_le_upBound`:
  exact equality $P_e(W^0) = 2P_e(W) - 2P_e(W)^2$, Bhattacharyya–error relations
  $1 - \sqrt{1 - Z(W)^2} \le 2P_e(W) \le Z(W)$, and one-step down bounds
  $2P_e(W)^2 \le P_e(W^1) \le \frac{1}{2} Z(W)^2$ and $2P_e(W^1) \le 1 - (1 - 2P_e(W))^2$.

## References

* Liuquan Yao, Zhichao Liu, Yuan Li, Huazi Zhang, Jun Wang, et al., *New Partial Orders of Polar
  Codes for BMSC*, arXiv:2404.06736 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace InformationTheory

private lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma sum_zmod2_eq {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) :
    (∑ u : ZMod 2, f u) = f 0 + f 1 := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair h01]

private lemma ceq_fwd {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelEquiv W Q) : ChannelDegraded W Q :=
  (channelEquiv_def W Q ▸ h).1

private lemma ceq_bwd {X Y₁ Y₂ : Type*} {W : DiscreteChannel X Y₁} {Q : DiscreteChannel X Y₂}
    (h : ChannelEquiv W Q) : ChannelDegraded Q W :=
  (channelEquiv_def W Q ▸ h).2

/-! ### 1. One-step and multi-step Arıkan channel polarization -/

section ChannelDefs

/-- One-step up (minus) Arıkan polarization transform $W^0 = W^-$ on a binary-input discrete
channel `W : DiscreteChannel (ZMod 2) Y`:
$W^0(y_1, y_2 \mid u_1) = \frac{1}{2} \sum_{u_2 \in \mathbb{F}_2}
W(y_1 \mid u_1 + u_2) W(y_2 \mid u_2)$. -/
def polarUpChannel {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    DiscreteChannel (ZMod 2) (Y × Y) :=
  fun u₁ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₂ ↦
    (W (u₁ + u₂)).bind fun y₁ ↦ (W u₂).map fun y₂ ↦ (y₁, y₂)

/-- Definitional expansion of `InformationTheory.polarUpChannel`. -/
theorem polarUpChannel_def {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    polarUpChannel W =
      fun u₁ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₂ ↦
        (W (u₁ + u₂)).bind fun y₁ ↦ (W u₂).map fun y₂ ↦ (y₁, y₂) :=
  (rfl)

/-- Pointwise transition probability of `polarUpChannel W`. -/
@[simp, grind =]
theorem polarUpChannel_apply {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (u₁ : ZMod 2) (y₁ y₂ : Y) :
    polarUpChannel W u₁ (y₁, y₂) =
      (2 : ℝ≥0∞)⁻¹ * (W u₁ y₁ * W 0 y₂ + W (u₁ + 1) y₁ * W 1 y₂) := by
  classical
  rw [polarUpChannel_def, PMF.bind_apply, tsum_fintype, sum_zmod2_eq]
  have hterm : ∀ u₂ : ZMod 2,
      (PMF.uniformFintype (ZMod 2) u₂) *
        ((W (u₁ + u₂)).bind fun a ↦ (W u₂).map fun b ↦ (a, b)) (y₁, y₂) =
        (2 : ℝ≥0∞)⁻¹ * (W (u₁ + u₂) y₁ * W u₂ y₂) := fun u₂ ↦ by
    rw [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, PMF.bind_apply, tsum_eq_single y₁]
    · rw [PMF.map_apply, tsum_eq_single y₂]
      · simp
      · intro b hb
        simp [hb.symm]
    · intro a ha
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b ↦ by simp [ha.symm], mul_zero]
  rw [hterm 0, hterm 1, add_zero, ← mul_add]

/-- Real-valued pointwise transition probability of `polarUpChannel W`. -/
theorem toReal_polarUpChannel_apply {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (u₁ : ZMod 2) (y₁ y₂ : Y) :
    (polarUpChannel W u₁ (y₁, y₂)).toReal =
      (1 / 2 : ℝ) *
        ((W u₁ y₁).toReal * (W 0 y₂).toReal + (W (u₁ + 1) y₁).toReal * (W 1 y₂).toReal) := by
  rw [polarUpChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, one_div]

/-- One-step down (plus) Arıkan polarization transform $W^1 = W^+$ on a binary-input discrete
channel `W : DiscreteChannel (ZMod 2) Y`:
$W^1(y_1, y_2, u_1 \mid u_2) = \frac{1}{2} W(y_1 \mid u_1 + u_2) W(y_2 \mid u_2)$. -/
def polarDownChannel {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    DiscreteChannel (ZMod 2) (Y × Y × ZMod 2) :=
  fun u₂ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
    (W (u₁ + u₂)).bind fun y₁ ↦ (W u₂).map fun y₂ ↦ (y₁, y₂, u₁)

/-- Definitional expansion of `InformationTheory.polarDownChannel`. -/
theorem polarDownChannel_def {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    polarDownChannel W =
      fun u₂ ↦ (PMF.uniformFintype (ZMod 2)).bind fun u₁ ↦
        (W (u₁ + u₂)).bind fun y₁ ↦ (W u₂).map fun y₂ ↦ (y₁, y₂, u₁) :=
  (rfl)

/-- Pointwise transition probability of `polarDownChannel W`. -/
@[simp, grind =]
theorem polarDownChannel_apply {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (u₂ : ZMod 2) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    polarDownChannel W u₂ (y₁, y₂, u₁) =
      (2 : ℝ≥0∞)⁻¹ * (W (u₁ + u₂) y₁ * W u₂ y₂) := by
  classical
  rw [polarDownChannel_def, PMF.bind_apply, tsum_eq_single u₁]
  · rw [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, PMF.bind_apply, tsum_eq_single y₁]
    · rw [PMF.map_apply, tsum_eq_single y₂]
      · simp
      · intro b hb
        simp [hb.symm]
    · intro a ha
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b ↦ by simp [ha.symm], mul_zero]
  · intro u' hu'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun a ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b ↦ by simp [hu'.symm], mul_zero], mul_zero]

/-- Real-valued pointwise transition probability of `polarDownChannel W`. -/
theorem toReal_polarDownChannel_apply {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (u₂ : ZMod 2) (y₁ y₂ : Y) (u₁ : ZMod 2) :
    (polarDownChannel W u₂ (y₁, y₂, u₁)).toReal =
      (1 / 2 : ℝ) * ((W (u₁ + u₂) y₁).toReal * (W u₂ y₂).toReal) := by
  rw [polarDownChannel_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_mul, one_div]

/-- Output alphabet of the synthesized polar channel along path `α : List Bool` starting from
output alphabet `Y`, where `false` corresponds to `0` (up transform) and `true` to `1`
(down transform), applied left-to-right. -/
@[expose] def PolarOutput.{u} (Y : Type u) : List Bool → Type u
  | [] => Y
  | false :: α => PolarOutput (Y × Y) α
  | true :: α => PolarOutput (Y × Y × ZMod 2) α

/-- Finite-type instance on `PolarOutput Y α` whenever `Y` is finite. -/
instance instFintypePolarOutput {Y : Type*} [Fintype Y] :
    (α : List Bool) → Fintype (PolarOutput Y α)
  | [] => (inferInstance : Fintype Y)
  | false :: α => @instFintypePolarOutput (Y × Y) inferInstance α
  | true :: α => @instFintypePolarOutput (Y × Y × ZMod 2) inferInstance α

/-- Synthesized polar channel `W^α : DiscreteChannel (ZMod 2) (PolarOutput Y α)` obtained by
iterating `polarUpChannel` (`false`) and `polarDownChannel` (`true`) left-to-right along `α`. -/
def polarChannel {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    (α : List Bool) → DiscreteChannel (ZMod 2) (PolarOutput Y α)
  | [] => W
  | false :: α => polarChannel (polarUpChannel W) α
  | true :: α => polarChannel (polarDownChannel W) α

/-- Evaluating `polarChannel` at the empty path yields `W`. -/
@[simp, grind =]
theorem polarChannel_nil {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    polarChannel W [] = W :=
  (rfl)

/-- Evaluating `polarChannel` at `false :: α` applies `polarUpChannel` first. -/
@[simp, grind =]
theorem polarChannel_cons_false {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    polarChannel W (false :: α) = polarChannel (polarUpChannel W) α :=
  (rfl)

/-- Evaluating `polarChannel` at `true :: α` applies `polarDownChannel` first. -/
@[simp, grind =]
theorem polarChannel_cons_true {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) (α : List Bool) :
    polarChannel W (true :: α) = polarChannel (polarDownChannel W) α :=
  (rfl)

/-- Evaluating `polarChannel` at `[false]` yields `polarUpChannel W`. -/
theorem polarChannel_singleton_false {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    polarChannel W [false] = polarUpChannel W :=
  (rfl)

/-- Evaluating `polarChannel` at `[true]` yields `polarDownChannel W`. -/
theorem polarChannel_singleton_true {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    polarChannel W [true] = polarDownChannel W :=
  (rfl)

/-- Canonical output-alphabet equivalence identifying `PolarOutput Y (α ++ γ)` with
`PolarOutput (PolarOutput Y α) γ`. -/
def polarOutputAppendEquiv.{u} (Y : Type u) :
    (α γ : List Bool) → PolarOutput Y (α ++ γ) ≃ PolarOutput (PolarOutput Y α) γ
  | [], _ => Equiv.refl _
  | false :: α, γ => polarOutputAppendEquiv (Y × Y) α γ
  | true :: α, γ => polarOutputAppendEquiv (Y × Y × ZMod 2) α γ

/-- Pushing forward `polarChannel W (α ++ γ)` along `polarOutputAppendEquiv Y α γ` yields
`polarChannel (polarChannel W α) γ`. -/
theorem polarChannel_append_map {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α γ : List Bool) (x : ZMod 2) :
    (polarChannel W (α ++ γ) x).map (polarOutputAppendEquiv Y α γ) =
      polarChannel (polarChannel W α) γ x := by
  induction α generalizing Y W with
  | nil =>
    change (polarChannel W γ x).map (Equiv.refl _) = polarChannel W γ x
    exact PMF.map_id _
  | cons b α ih =>
    cases b with
    | false => exact ih (polarUpChannel W)
    | true => exact ih (polarDownChannel W)

/-- Path concatenation gives degradation equivalence $W^{\alpha \gamma} \equiv (W^\alpha)^\gamma$.
-/
theorem polarChannel_append_equiv {Y : Type*} (W : DiscreteChannel (ZMod 2) Y)
    (α γ : List Bool) :
    ChannelEquiv (polarChannel W (α ++ γ)) (polarChannel (polarChannel W α) γ) := by
  rw [channelEquiv_def]
  refine ⟨channelDegraded_of_map (polarOutputAppendEquiv Y α γ).symm (fun x ↦ ?_),
    channelDegraded_of_map (polarOutputAppendEquiv Y α γ) (fun x ↦ ?_)⟩
  · rw [← polarChannel_append_map W α γ x, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  · exact (polarChannel_append_map W α γ x).symm

/-- `bhattacharyyaCoeff` respects path concatenation `α ++ γ`. -/
@[simp, grind =]
theorem bhattacharyyaCoeff_polarChannel_append {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α γ : List Bool) (x₀ x₁ : ZMod 2) :
    bhattacharyyaCoeff (polarChannel W (α ++ γ)) x₀ x₁ =
      bhattacharyyaCoeff (polarChannel (polarChannel W α) γ) x₀ x₁ := by
  have heq := polarChannel_append_equiv W α γ
  exact le_antisymm (bhattacharyyaCoeff_le_of_channelDegraded (ceq_bwd heq) x₀ x₁)
    (bhattacharyyaCoeff_le_of_channelDegraded (ceq_fwd heq) x₀ x₁)

/-- `binaryErrorProb` respects path concatenation `α ++ γ`. -/
@[simp, grind =]
theorem binaryErrorProb_polarChannel_append {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α γ : List Bool) :
    binaryErrorProb (polarChannel W (α ++ γ)) =
      binaryErrorProb (polarChannel (polarChannel W α) γ) := by
  have heq := polarChannel_append_equiv W α γ
  exact le_antisymm (binaryErrorProb_le_of_channelDegraded (ceq_bwd heq))
    (binaryErrorProb_le_of_channelDegraded (ceq_fwd heq))

/-- `binarySymmetricCapacity` respects path concatenation `α ++ γ`. -/
@[simp, grind =]
theorem binarySymmetricCapacity_polarChannel_append {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) (α γ : List Bool) :
    binarySymmetricCapacity (polarChannel W (α ++ γ)) =
      binarySymmetricCapacity (polarChannel (polarChannel W α) γ) := by
  have heq := polarChannel_append_equiv W α γ
  exact le_antisymm (binarySymmetricCapacity_le_of_channelDegraded (ceq_fwd heq))
    (binarySymmetricCapacity_le_of_channelDegraded (ceq_bwd heq))

end ChannelDefs

/-! ### 2. Closure of BMSCs under polarization -/

section BMSCPreservation

/-- The one-step up polarization transform `polarUpChannel` preserves `IsBMSC`. -/
theorem isBMSC_polarUpChannel {Y : Type*} {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBMSC W) : IsBMSC (polarUpChannel W) := by
  rw [isBMSC_iff] at hW ⊢
  obtain ⟨π, hπ, hsym⟩ := hW
  have hsym0 : ∀ y : Y, W 0 y = W 1 (π y) := fun y ↦ by
    rw [hsym (π y), hπ y]
  refine ⟨fun (y₁, y₂) ↦ (π y₁, y₂), fun (y₁, y₂) ↦ ?_, fun (y₁, y₂) ↦ ?_⟩
  · simp [hπ y₁]
  · simp only [polarUpChannel_apply, zero_add]
    rw [show (1 : ZMod 2) + 1 = 0 by decide, hsym y₁, hsym0 y₁]

/-- The one-step down polarization transform `polarDownChannel` preserves `IsBMSC`. -/
theorem isBMSC_polarDownChannel {Y : Type*} {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBMSC W) : IsBMSC (polarDownChannel W) := by
  rw [isBMSC_iff] at hW ⊢
  obtain ⟨π, hπ, hsym⟩ := hW
  have hsym0 : ∀ y : Y, W 0 y = W 1 (π y) := fun y ↦ by
    rw [hsym (π y), hπ y]
  refine ⟨fun (y₁, y₂, u₁) ↦ (π y₁, π y₂, u₁), fun (y₁, y₂, u₁) ↦ ?_, fun (y₁, y₂, u₁) ↦ ?_⟩
  · simp [hπ y₁, hπ y₂]
  · simp only [polarDownChannel_apply, add_zero]
    rw [hsym y₂]
    rcases zmod2_cases u₁ with rfl | rfl
    · simp [hsym y₁]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, hsym0 y₁]

/-- Multi-step channel polarization preserves `IsBMSC` for every path `α : List Bool`. -/
theorem isBMSC_polarChannel {Y : Type*} {W : DiscreteChannel (ZMod 2) Y}
    (hW : IsBMSC W) (α : List Bool) : IsBMSC (polarChannel W α) := by
  induction α generalizing Y W with
  | nil => exact hW
  | cons b α ih =>
    cases b with
    | false => exact ih (isBMSC_polarUpChannel hW)
    | true => exact ih (isBMSC_polarDownChannel hW)

end BMSCPreservation

/-! ### 3. Stochastic degradation monotonicity and universal partial-order soundness -/

section PolarDegradation

/-- `polarUpChannel` is monotone with respect to stochastic degradation:
$W \preceq Q \implies W^0 \preceq Q^0$. -/
theorem polarUpChannel_degraded {Y₁ Y₂ : Type*} {W : DiscreteChannel (ZMod 2) Y₁}
    {Q : DiscreteChannel (ZMod 2) Y₂} (h : ChannelDegraded W Q) :
    ChannelDegraded (polarUpChannel W) (polarUpChannel Q) := by
  rw [channelDegraded_def] at h ⊢
  obtain ⟨P, hP⟩ := h
  refine ⟨fun (z₁, z₂) ↦ (P z₁).bind fun y₁ ↦ (P z₂).map fun y₂ ↦ (y₁, y₂), fun x ↦ ?_⟩
  rw [polarUpChannel_def, polarUpChannel_def]
  dsimp only
  rw [PMF.bind_bind]
  congr 1; funext u₂
  rw [hP (x + u₂), hP u₂, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext z₁
  simp_rw [PMF.map_bind]
  rw [PMF.bind_map, PMF.bind_comm (P z₁) (Q u₂)]
  rfl

/-- `polarDownChannel` is monotone with respect to stochastic degradation:
$W \preceq Q \implies W^1 \preceq Q^1$. -/
theorem polarDownChannel_degraded {Y₁ Y₂ : Type*} {W : DiscreteChannel (ZMod 2) Y₁}
    {Q : DiscreteChannel (ZMod 2) Y₂} (h : ChannelDegraded W Q) :
    ChannelDegraded (polarDownChannel W) (polarDownChannel Q) := by
  rw [channelDegraded_def] at h ⊢
  obtain ⟨P, hP⟩ := h
  refine ⟨fun (z₁, z₂, u₁) ↦ (P z₁).bind fun y₁ ↦ (P z₂).map fun y₂ ↦ (y₁, y₂, u₁), fun x ↦ ?_⟩
  rw [polarDownChannel_def, polarDownChannel_def]
  dsimp only
  rw [PMF.bind_bind]
  congr 1; funext u₁
  rw [hP (u₁ + x), hP x, PMF.bind_bind, PMF.bind_bind]
  congr 1; funext z₁
  simp_rw [PMF.map_bind]
  rw [PMF.bind_map, PMF.bind_comm (P z₁) (Q x)]
  rfl

/-- Multi-step channel polarization is monotone under stochastic degradation:
$W \preceq Q \implies W^\alpha \preceq Q^\alpha$ for every path `α : List Bool`. -/
theorem polarChannel_degraded_mono {Y₁ Y₂ : Type*} {W : DiscreteChannel (ZMod 2) Y₁}
    {Q : DiscreteChannel (ZMod 2) Y₂} (α : List Bool) (h : ChannelDegraded W Q) :
    ChannelDegraded (polarChannel W α) (polarChannel Q α) := by
  induction α generalizing Y₁ Y₂ W Q with
  | nil => exact h
  | cons b α ih =>
    cases b with
    | false => exact ih (polarUpChannel_degraded h)
    | true => exact ih (polarDownChannel_degraded h)

/-- Universal one-step ordering: $W^0 \preceq W^1$ for every binary-input discrete channel `W`. -/
theorem polarUpChannel_degraded_polarDownChannel {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) :
    ChannelDegraded (polarUpChannel W) (polarDownChannel W) := by
  rw [channelDegraded_def]
  refine ⟨fun (y₁, _, u₁) ↦ (W u₁).map fun y₂ ↦ (y₁, y₂), fun x ↦ ?_⟩
  rw [polarUpChannel_def, polarDownChannel_def]
  dsimp only
  rw [PMF.bind_bind]
  congr 1; funext u₁
  rw [PMF.bind_bind, add_comm x u₁]
  congr 1; funext y₁
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [PMF.bind_const]

/-- Universal two-step ordering: $W^{01} \preceq W^{10}$ for every binary-input discrete
channel `W`. -/
theorem polarUpDown_degraded_polarDownUp {Y : Type*} (W : DiscreteChannel (ZMod 2) Y) :
    ChannelDegraded (polarChannel W [false, true]) (polarChannel W [true, false]) := by
  classical
  let f : (Y × Y × ZMod 2) × (Y × Y × ZMod 2) → (Y × Y) × (Y × Y) × ZMod 2 :=
    fun ((x₁, x₂, b₁), (x₃, x₄, b₂)) ↦ ((x₁, x₃), (x₂, x₄), b₁ + b₂)
  refine channelDegraded_of_map f fun x ↦ ?_
  change polarDownChannel (polarUpChannel W) x =
    (polarUpChannel (polarDownChannel W) x).map f
  let e : (ZMod 2 × Y × Y × ZMod 2 × Y × Y) ≃ (Y × Y × ZMod 2) × (Y × Y × ZMod 2) :=
    { toFun := fun (b₂, x₁, x₃, b₁, x₂, x₄) ↦ ((x₁, x₂, b₁), (x₃, x₄, b₂))
      invFun := fun ((x₁, x₂, b₁), (x₃, x₄, b₂)) ↦ (b₂, x₁, x₃, b₁, x₂, x₄)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he : ∀ b₂ x₁ x₃ b₁ x₂ x₄,
      e (b₂, x₁, x₃, b₁, x₂, x₄) = ((x₁, x₂, b₁), (x₃, x₄, b₂)) := fun _ _ _ _ _ _ ↦ rfl
  ext ⟨⟨y₁, y₂⟩, ⟨y₃, y₄⟩, u₁⟩
  rw [PMF.map_apply, ← e.tsum_eq]
  simp only [_root_.tsum_prod', he]
  dsimp only [f]
  rw [tsum_fintype, sum_zmod2_eq]
  have hcol : ∀ b₂ : ZMod 2,
      (∑' x₁ : Y, ∑' x₃ : Y, ∑' b₁ : ZMod 2, ∑' x₂ : Y, ∑' x₄ : Y,
        if ((y₁, y₂), (y₃, y₄), u₁) = ((x₁, x₃), (x₂, x₄), b₁ + b₂) then
          polarUpChannel (polarDownChannel W) x ((x₁, x₂, b₁), (x₃, x₄, b₂))
        else 0) =
        polarUpChannel (polarDownChannel W) x ((y₁, y₃, u₁ + b₂), (y₂, y₄, b₂)) := by
    intro b₂
    rw [tsum_eq_single y₁]
    · rw [tsum_eq_single y₂]
      · rw [tsum_eq_single (u₁ + b₂)]
        · rw [tsum_eq_single y₃]
          · rw [tsum_eq_single y₄]
            · have hu : u₁ = (u₁ + b₂) + b₂ := by
                rcases zmod2_cases u₁ with rfl | rfl <;>
                  rcases zmod2_cases b₂ with rfl | rfl <;> decide
              rw [← hu, ite_eq_left rfl]
            · intro x₄ hx₄
              rw [ite_eq_right fun heq ↦ hx₄
                (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).1).2.symm]
          · intro x₂ hx₂
            refine tsum_eq_zero_iff.mpr fun x₄ ↦ ?_
            rw [ite_eq_right fun heq ↦ hx₂
              (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).1).1.symm]
        · intro b₁ hb₁
          refine tsum_eq_zero_iff.mpr fun x₂ ↦ tsum_eq_zero_iff.mpr fun x₄ ↦ ?_
          have hne : u₁ ≠ b₁ + b₂ := fun heq ↦ hb₁ (by
            rcases zmod2_cases u₁ with rfl | rfl <;>
              rcases zmod2_cases b₁ with rfl | rfl <;>
              rcases zmod2_cases b₂ with rfl | rfl <;>
              contradiction)
          rw [ite_eq_right fun heq ↦ hne (Prod.mk.inj (Prod.mk.inj heq).2).2]
      · intro x₃ hx₃
        refine tsum_eq_zero_iff.mpr fun b₁ ↦ tsum_eq_zero_iff.mpr fun x₂ ↦
          tsum_eq_zero_iff.mpr fun x₄ ↦ ?_
        rw [ite_eq_right fun heq ↦ hx₃ (Prod.mk.inj (Prod.mk.inj heq).1).2.symm]
    · intro x₁ hx₁
      refine tsum_eq_zero_iff.mpr fun x₃ ↦ tsum_eq_zero_iff.mpr fun b₁ ↦
        tsum_eq_zero_iff.mpr fun x₂ ↦ tsum_eq_zero_iff.mpr fun x₄ ↦ ?_
      rw [ite_eq_right fun heq ↦ hx₁ (Prod.mk.inj (Prod.mk.inj heq).1).1.symm]
  rw [hcol 0, hcol 1]
  simp only [polarDownChannel_apply, polarUpChannel_apply]
  rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp only [add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide] <;> ring

private theorem polarChannel_degraded_zero_one_rep {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) :
    ChannelDegraded (polarChannel W (false :: List.replicate n true))
      (polarChannel W (List.replicate n true ++ [false])) := by
  induction n generalizing Y W with
  | zero => exact channelDegraded_refl _
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have h1 : ChannelDegraded (polarChannel W (false :: true :: List.replicate n true))
        (polarChannel W (true :: false :: List.replicate n true)) := by
      have hfst : false :: true :: List.replicate n true =
          [false, true] ++ List.replicate n true := rfl
      have hsnd : true :: false :: List.replicate n true =
          [true, false] ++ List.replicate n true := rfl
      rw [hfst, hsnd]
      exact channelDegraded_trans (ceq_fwd (polarChannel_append_equiv W [false, true] _))
        (channelDegraded_trans
          (polarChannel_degraded_mono (List.replicate n true)
            (polarUpDown_degraded_polarDownUp W))
          (ceq_bwd (polarChannel_append_equiv W [true, false] _)))
    exact channelDegraded_trans h1 (ih (polarDownChannel W))

private theorem polarChannel_degraded_zero_rep_one {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) (n : ℕ) :
    ChannelDegraded (polarChannel W (List.replicate n false ++ [true]))
      (polarChannel W (true :: List.replicate n false)) := by
  induction n generalizing Y W with
  | zero => exact channelDegraded_refl _
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have h2 : ChannelDegraded (polarChannel W (false :: true :: List.replicate n false))
        (polarChannel W (true :: false :: List.replicate n false)) := by
      have hfst : false :: true :: List.replicate n false =
          [false, true] ++ List.replicate n false := rfl
      have hsnd : true :: false :: List.replicate n false =
          [true, false] ++ List.replicate n false := rfl
      rw [hfst, hsnd]
      exact channelDegraded_trans (ceq_fwd (polarChannel_append_equiv W [false, true] _))
        (channelDegraded_trans
          (polarChannel_degraded_mono (List.replicate n false)
            (polarUpDown_degraded_polarDownUp W))
          (ceq_bwd (polarChannel_append_equiv W [true, false] _)))
    exact channelDegraded_trans (ih (polarUpChannel W)) h2

/-- Middle-string preservation for channel degradation: if $V_1^{1^n} \preceq V_2^{0^n}$, then
$V_1^{\eta 1^n} \preceq V_2^{\eta 0^n}$ for every path prefix `η : List Bool`. -/
theorem polarChannel_degraded_insert_middle {Y₁ Y₂ : Type*}
    {V₁ : DiscreteChannel (ZMod 2) Y₁} {V₂ : DiscreteChannel (ZMod 2) Y₂}
    (n : ℕ) (h : ChannelDegraded (polarChannel V₁ (List.replicate n true))
      (polarChannel V₂ (List.replicate n false))) (η : List Bool) :
    ChannelDegraded (polarChannel V₁ (η ++ List.replicate n true))
      (polarChannel V₂ (η ++ List.replicate n false)) := by
  induction η using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton η b ih =>
    have hL0 : (η ++ [b]) ++ List.replicate n true = η ++ b :: List.replicate n true := by
      simp
    have hR0 : (η ++ [b]) ++ List.replicate n false = η ++ b :: List.replicate n false := by
      simp
    change ChannelDegraded (polarChannel V₁ ((η ++ [b]) ++ List.replicate n true))
      (polarChannel V₂ ((η ++ [b]) ++ List.replicate n false))
    rw [hL0, hR0]
    have hrep (c : Bool) : (η ++ List.replicate n c) ++ [c] = η ++ c :: List.replicate n c := by
      rw [List.append_assoc, ← List.replicate_succ', List.replicate_succ]
    cases b with
    | false =>
      have hL : ChannelDegraded (polarChannel V₁ (η ++ false :: List.replicate n true))
          (polarChannel V₁ ((η ++ List.replicate n true) ++ [false])) :=
        channelDegraded_trans
          (ceq_fwd (polarChannel_append_equiv V₁ η (false :: List.replicate n true)))
          (channelDegraded_trans (polarChannel_degraded_zero_one_rep (polarChannel V₁ η) n)
            (channelDegraded_trans
              (ceq_fwd (polarChannel_append_equiv (polarChannel V₁ η)
                (List.replicate n true) [false]))
              (channelDegraded_trans
                (polarUpChannel_degraded (ceq_bwd (polarChannel_append_equiv V₁ η _)))
                (ceq_bwd (polarChannel_append_equiv V₁ (η ++ List.replicate n true) [false])))))
      have hM : ChannelDegraded (polarChannel V₁ ((η ++ List.replicate n true) ++ [false]))
          (polarChannel V₂ (η ++ false :: List.replicate n false)) := by
        have hM0 : ChannelDegraded (polarChannel V₁ ((η ++ List.replicate n true) ++ [false]))
            (polarChannel V₂ ((η ++ List.replicate n false) ++ [false])) :=
          channelDegraded_trans
            (ceq_fwd (polarChannel_append_equiv V₁ (η ++ List.replicate n true) [false]))
            (channelDegraded_trans (polarUpChannel_degraded ih)
              (ceq_bwd (polarChannel_append_equiv V₂ (η ++ List.replicate n false) [false])))
        rwa [hrep false] at hM0
      exact channelDegraded_trans hL hM
    | true =>
      have hM : ChannelDegraded (polarChannel V₁ (η ++ true :: List.replicate n true))
          (polarChannel V₂ ((η ++ List.replicate n false) ++ [true])) := by
        have hM0 : ChannelDegraded (polarChannel V₁ ((η ++ List.replicate n true) ++ [true]))
            (polarChannel V₂ ((η ++ List.replicate n false) ++ [true])) :=
          channelDegraded_trans
            (ceq_fwd (polarChannel_append_equiv V₁ (η ++ List.replicate n true) [true]))
            (channelDegraded_trans (polarDownChannel_degraded ih)
              (ceq_bwd (polarChannel_append_equiv V₂ (η ++ List.replicate n false) [true])))
        rwa [hrep true] at hM0
      have hR : ChannelDegraded (polarChannel V₂ ((η ++ List.replicate n false) ++ [true]))
          (polarChannel V₂ (η ++ true :: List.replicate n false)) := by
        rw [List.append_assoc]
        exact channelDegraded_trans
          (ceq_fwd (polarChannel_append_equiv V₂ η (List.replicate n false ++ [true])))
          (channelDegraded_trans (polarChannel_degraded_zero_rep_one (polarChannel V₂ η) n)
            (ceq_bwd (polarChannel_append_equiv V₂ η (true :: List.replicate n false))))
      exact channelDegraded_trans hM hR

/-- Convert a binary channel index `i : Fin (2 ^ n)` (MSB first) to its length-`n` polarization
path `List Bool`. -/
def polarFinToPath (n : ℕ) (i : Fin (2 ^ n)) : List Bool :=
  List.ofFn fun k : Fin n ↦ i.val.testBit (n - 1 - k.val)

/-- Convert a polarization path `α : List Bool` (MSB first) to its integer index in
`Fin (2 ^ α.length)`. -/
def polarPathToFin : (α : List Bool) → Fin (2 ^ α.length)
  | [] => 0
  | b :: α =>
    let r := polarPathToFin α
    ⟨(if b then 2 ^ α.length else 0) + r.val, by
      have hr := r.isLt
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.length_cons, pow_succ']
        exact hr.trans_le (Nat.le_mul_of_pos_left _ (by norm_num))
      | true =>
        simp only [↓reduceIte, List.length_cons, pow_succ']
        omega⟩

private lemma polarChannel_degraded_of_bit_le {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) :
    ∀ {α γ : List Bool} (hlen : α.length = γ.length),
      (∀ k (hk : k < α.length), α[k] = true → γ[k]'(hlen ▸ hk) = true) →
      ChannelDegraded (polarChannel W α) (polarChannel W γ)
  | [], [], _, _ => channelDegraded_refl _
  | a :: α, c :: γ, hlen, hbit => by
    have hlen' : α.length = γ.length := by simpa using hlen
    have htail : ∀ k (hk : k < α.length), α[k] = true → γ[k]'(hlen' ▸ hk) = true := by
      intro k hk ha
      exact hbit (k + 1) (Nat.succ_lt_succ hk) (by simpa using ha)
    cases a with
    | false =>
      cases c with
      | false => exact polarChannel_degraded_of_bit_le (polarUpChannel W) hlen' htail
      | true =>
        exact channelDegraded_trans
          (polarChannel_degraded_mono α (polarUpChannel_degraded_polarDownChannel W))
          (polarChannel_degraded_of_bit_le (polarDownChannel W) hlen' htail)
    | true =>
      cases c with
      | false =>
        have h0 := hbit 0 (by simp) (by simp)
        simp at h0
      | true => exact polarChannel_degraded_of_bit_le (polarDownChannel W) hlen' htail

private lemma polarChannel_degraded_of_adj_swap {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) {n k : ℕ} (hk : k + 1 < n) :
    ∀ {α γ : List Bool} (hα : α.length = n) (hγ : γ.length = n),
      α[k]'(by omega) = false → α[k + 1]'(by omega) = true →
      γ[k]'(by omega) = true → γ[k + 1]'(by omega) = false →
      (∀ r (hr : r < n), r ≠ k → r ≠ k + 1 → α[r]'(by omega) = γ[r]'(by omega)) →
      ChannelDegraded (polarChannel W α) (polarChannel W γ) := by
  induction n generalizing Y W k with
  | zero => omega
  | succ n ih =>
    intro α γ hα hγ hα0 hα1 hγ0 hγ1 hrest
    cases α with
    | nil => simp at hα
    | cons a α' =>
      cases γ with
      | nil => simp at hγ
      | cons c γ' =>
        have hα' : α'.length = n := by simpa using hα
        have hγ' : γ'.length = n := by simpa using hγ
        cases k with
        | zero =>
          cases α' with
          | nil => simp at hα'; omega
          | cons a' α'' =>
            cases γ' with
            | nil => simp at hγ'; omega
            | cons c' γ'' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hα0 hα1 hγ0 hγ1
              subst hα0; subst hα1; subst hγ0; subst hγ1
              have htail : α'' = γ'' := List.ext_getElem (by simpa using hα'.trans hγ'.symm)
                fun r hr1 hr2 ↦ by
                  have := hrest (r + 2) (by simp only [List.length_cons] at hα'; omega)
                    (by omega) (by omega)
                  simpa using this
              subst htail
              have hfst : false :: true :: α'' = [false, true] ++ α'' := rfl
              have hsnd : true :: false :: α'' = [true, false] ++ α'' := rfl
              rw [hfst, hsnd]
              exact channelDegraded_trans (ceq_fwd (polarChannel_append_equiv W [false, true] α''))
                (channelDegraded_trans
                  (polarChannel_degraded_mono α'' (polarUpDown_degraded_polarDownUp W))
                  (ceq_bwd (polarChannel_append_equiv W [true, false] α'')))
        | succ k =>
          have h0 : a = c := by
            have := hrest 0 (by omega) (by omega) (by omega)
            simpa using this
          subst h0
          cases a with
          | false =>
            exact ih (polarUpChannel W) (k := k) (by omega) hα' hγ'
              (by simpa using hα0) (by simpa using hα1)
              (by simpa using hγ0) (by simpa using hγ1)
              (fun r hr hrk hrk1 ↦ by
                have := hrest (r + 1) (by omega) (by omega) (by omega)
                simpa using this)
          | true =>
            exact ih (polarDownChannel W) (k := k) (by omega) hα' hγ'
              (by simpa using hα0) (by simpa using hα1)
              (by simpa using hγ0) (by simpa using hγ1)
              (fun r hr hrk hrk1 ↦ by
                have := hrest (r + 1) (by omega) (by omega) (by omega)
                simpa using this)

/-- **Soundness of the universal polar partial order**: for any discrete channel `W` and indices
`i, j : Fin (2 ^ n)`, `PolarChannelLE n i j` implies `polarChannel W (polarFinToPath n i)` is
stochastically degraded with respect to `polarChannel W (polarFinToPath n j)`. -/
theorem polarChannel_degraded_of_polarChannelLE {Y : Type*}
    (W : DiscreteChannel (ZMod 2) Y) {n : ℕ} {i j : Fin (2 ^ n)}
    (h : PolarChannelLE n i j) :
    ChannelDegraded (polarChannel W (polarFinToPath n i))
      (polarChannel W (polarFinToPath n j)) := by
  rw [polarChannelLE_def] at h
  induction h with
  | refl => exact channelDegraded_refl _
  | @tail b c _ hstep ih =>
    refine channelDegraded_trans ih ?_
    rcases hstep with hdom | hswap
    · rw [polarBitDom_def] at hdom
      refine polarChannel_degraded_of_bit_le W (by simp [polarFinToPath]) fun k hk hbk ↦ ?_
      simp only [polarFinToPath, List.length_ofFn] at hk
      simp only [polarFinToPath, List.getElem_ofFn] at hbk ⊢
      exact hdom (n - 1 - k) (by omega) hbk
    · have hswap_tb := polarLeftSwap_iff_testBit.mp hswap
      obtain ⟨l', hl', hb0', hb1', hc0, hc1, hrest⟩ := hswap_tb
      refine polarChannel_degraded_of_adj_swap W (n := n) (k := n - 2 - l') (by omega)
        (by simp [polarFinToPath]) (by simp [polarFinToPath]) ?_ ?_ ?_ ?_ ?_
      · simp only [polarFinToPath, List.getElem_ofFn,
          show n - 1 - (n - 2 - l') = l' + 1 by omega]
        exact hb1'
      · simp only [polarFinToPath, List.getElem_ofFn,
          show n - 1 - (n - 2 - l' + 1) = l' by omega]
        exact hb0'
      · simp only [polarFinToPath, List.getElem_ofFn,
          show n - 1 - (n - 2 - l') = l' + 1 by omega]
        exact hc1
      · simp only [polarFinToPath, List.getElem_ofFn,
          show n - 1 - (n - 2 - l' + 1) = l' by omega]
        exact hc0
      · intro r hr hr1 hr2
        simp only [polarFinToPath, List.getElem_ofFn]
        exact (hrest (n - 1 - r) (by omega) (by omega)).symm

end PolarDegradation

/-! ### 4. One-step Bhattacharyya polarization equality and extremal bounds -/

section BhattacharyyaBounds

/-- Exact Bhattacharyya parameter of the down-polarized channel: $Z(W^1) = Z(W)^2$. -/
@[simp, grind =]
theorem bhattacharyyaCoeff_polarDownChannel {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    bhattacharyyaCoeff (polarDownChannel W) 0 1 = bhattacharyyaCoeff W 0 1 ^ 2 := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_prod_type]
  have hinner : ∀ y₁ : Y, (∑ y : Y × ZMod 2,
      Real.sqrt ((polarDownChannel W 0 (y₁, y)).toReal *
        (polarDownChannel W 1 (y₁, y)).toReal)) =
      Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) * bhattacharyyaCoeff W 0 1 := fun y₁ ↦ by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ y₂ : Y, (∑ u₁ : ZMod 2,
        Real.sqrt ((polarDownChannel W 0 (y₁, y₂, u₁)).toReal *
          (polarDownChannel W 1 (y₁, y₂, u₁)).toReal)) =
        Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) *
          Real.sqrt ((W 0 y₂).toReal * (W 1 y₂).toReal) := fun y₂ ↦ by
      rw [sum_zmod2_eq]
      simp only [toReal_polarDownChannel_apply, add_zero, zero_add]
      have hterm0 : Real.sqrt (((1 / 2 : ℝ) * ((W 0 y₁).toReal * (W 0 y₂).toReal)) *
          ((1 / 2 : ℝ) * ((W 1 y₁).toReal * (W 1 y₂).toReal))) =
          (1 / 2 : ℝ) * (Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) *
            Real.sqrt ((W 0 y₂).toReal * (W 1 y₂).toReal)) := by
        rw [show ((1 / 2 : ℝ) * ((W 0 y₁).toReal * (W 0 y₂).toReal)) *
            ((1 / 2 : ℝ) * ((W 1 y₁).toReal * (W 1 y₂).toReal)) =
            (1 / 2 : ℝ) ^ 2 *
              (((W 0 y₁).toReal * (W 1 y₁).toReal) *
                ((W 0 y₂).toReal * (W 1 y₂).toReal)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
          Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hterm1 : Real.sqrt (((1 / 2 : ℝ) * ((W 1 y₁).toReal * (W 0 y₂).toReal)) *
          ((1 / 2 : ℝ) * ((W (1 + 1) y₁).toReal * (W 1 y₂).toReal))) =
          (1 / 2 : ℝ) * (Real.sqrt ((W 0 y₁).toReal * (W 1 y₁).toReal) *
            Real.sqrt ((W 0 y₂).toReal * (W 1 y₂).toReal)) := by
        rw [show (1 : ZMod 2) + 1 = 0 by decide,
          show ((1 / 2 : ℝ) * ((W 1 y₁).toReal * (W 0 y₂).toReal)) *
            ((1 / 2 : ℝ) * ((W 0 y₁).toReal * (W 1 y₂).toReal)) =
            (1 / 2 : ℝ) ^ 2 *
              (((W 0 y₁).toReal * (W 1 y₁).toReal) *
                ((W 0 y₂).toReal * (W 1 y₂).toReal)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
          Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      rw [hterm0, hterm1]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    rw [← bhattacharyyaCoeff_def]
  simp_rw [hinner, ← Finset.sum_mul, ← bhattacharyyaCoeff_def, sq]

/-- Upper Bhattacharyya bound for the up-polarized channel:
$Z(W^0) \le 2 Z(W) - Z(W)^2 = 1 - (1 - Z(W))^2$. -/
theorem bhattacharyyaCoeff_polarUpChannel_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    bhattacharyyaCoeff (polarUpChannel W) 0 1 ≤
      2 * bhattacharyyaCoeff W 0 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by
  let a : Y → ℝ := fun y ↦ (W 0 y).toReal
  let b : Y → ℝ := fun y ↦ (W 1 y).toReal
  let s : Y → ℝ := fun y ↦ a y + b y
  let u : Y → ℝ := fun y ↦ Real.sqrt (a y * b y)
  have hpt : ∀ y₁ y₂ : Y,
      Real.sqrt ((polarUpChannel W 0 (y₁, y₂)).toReal *
        (polarUpChannel W 1 (y₁, y₂)).toReal) ≤
        (1 / 2 : ℝ) * (s y₁ * u y₂ + s y₂ * u y₁ - 2 * u y₁ * u y₂) := fun y₁ y₂ ↦ by
    simp only [toReal_polarUpChannel_apply, zero_add]
    rw [show (1 : ZMod 2) + 1 = 0 by decide]
    have ha₁ : 0 ≤ a y₁ := ENNReal.toReal_nonneg
    have hb₁ : 0 ≤ b y₁ := ENNReal.toReal_nonneg
    have ha₂ : 0 ≤ a y₂ := ENNReal.toReal_nonneg
    have hb₂ : 0 ≤ b y₂ := ENNReal.toReal_nonneg
    have hu₁ : 0 ≤ u y₁ := Real.sqrt_nonneg _
    have hu₂ : 0 ≤ u y₂ := Real.sqrt_nonneg _
    have hs₁ : 2 * u y₁ ≤ s y₁ := by
      have hsq : (2 * u y₁) ^ 2 ≤ s y₁ ^ 2 := by
        calc
          (2 * u y₁) ^ 2 = 4 * (a y₁ * b y₁) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg ha₁ hb₁)]; ring
          _ ≤ (a y₁ + b y₁) ^ 2 := by nlinarith [sq_nonneg (a y₁ - b y₁)]
      nlinarith
    have hs₂ : 2 * u y₂ ≤ s y₂ := by
      have hsq : (2 * u y₂) ^ 2 ≤ s y₂ ^ 2 := by
        calc
          (2 * u y₂) ^ 2 = 4 * (a y₂ * b y₂) := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg ha₂ hb₂)]; ring
          _ ≤ (a y₂ + b y₂) ^ 2 := by nlinarith [sq_nonneg (a y₂ - b y₂)]
      nlinarith
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (s y₁ * u y₂ + s y₂ * u y₁ - 2 * u y₁ * u y₂) := by
      nlinarith
    refine Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩
    have hu₁_sq : u y₁ ^ 2 = a y₁ * b y₁ := Real.sq_sqrt (mul_nonneg ha₁ hb₁)
    have hu₂_sq : u y₂ ^ 2 = a y₂ * b y₂ := Real.sq_sqrt (mul_nonneg ha₂ hb₂)
    have hdiff : (s y₁ * u y₂ + s y₂ * u y₁ - 2 * u y₁ * u y₂) ^ 2 -
        ((a y₁ * a y₂ + b y₁ * b y₂) * (b y₁ * a y₂ + a y₁ * b y₂)) =
        2 * u y₁ * u y₂ * ((s y₁ - 2 * u y₁) * (s y₂ - 2 * u y₂)) := by
      have h1 : (a y₁ * a y₂ + b y₁ * b y₂) * (b y₁ * a y₂ + a y₁ * b y₂) =
          u y₁ ^ 2 * (s y₂ ^ 2 - 2 * u y₂ ^ 2) + u y₂ ^ 2 * (s y₁ ^ 2 - 2 * u y₁ ^ 2) := by
        rw [hu₁_sq, hu₂_sq]
        dsimp [s]
        ring
      rw [h1]
      ring
    have hprod_nn : 0 ≤ 2 * u y₁ * u y₂ * ((s y₁ - 2 * u y₁) * (s y₂ - 2 * u y₂)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu₁) hu₂)
        (mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hs₂))
    nlinarith
  have hsa : ∑ y : Y, a y = 1 := PMF.sum_toReal_eq_one (W 0)
  have hsb : ∑ y : Y, b y = 1 := PMF.sum_toReal_eq_one (W 1)
  have hss : ∑ y : Y, s y = 2 := by
    change ∑ y : Y, (a y + b y) = 2
    rw [Finset.sum_add_distrib, hsa, hsb]
    norm_num
  have hsu : ∑ y : Y, u y = bhattacharyyaCoeff W 0 1 := (bhattacharyyaCoeff_def W 0 1).symm
  calc
    bhattacharyyaCoeff (polarUpChannel W) 0 1
      = ∑ p : Y × Y, Real.sqrt ((polarUpChannel W 0 p).toReal * (polarUpChannel W 1 p).toReal) :=
        bhattacharyyaCoeff_def _ _ _
    _ ≤ ∑ p : Y × Y, (1 / 2 : ℝ) * (s p.1 * u p.2 + s p.2 * u p.1 - 2 * u p.1 * u p.2) :=
        Finset.sum_le_sum fun p _ ↦ hpt p.1 p.2
    _ = (1 / 2 : ℝ) * ∑ y₁ : Y, ∑ y₂ : Y,
          (s y₁ * u y₂ + s y₂ * u y₁ - 2 * u y₁ * u y₂) := by
        rw [Fintype.sum_prod_type]
        dsimp only
        simp_rw [← Finset.mul_sum]
    _ = 2 * bhattacharyyaCoeff W 0 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by
        have h1 : (∑ y₁ : Y, ∑ y₂ : Y, s y₁ * u y₂) = 2 * bhattacharyyaCoeff W 0 1 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hss, hsu]
        have h2 : (∑ y₁ : Y, ∑ y₂ : Y, s y₂ * u y₁) = 2 * bhattacharyyaCoeff W 0 1 := by
          simp_rw [← Finset.sum_mul, hss, ← Finset.mul_sum, hsu]
        have h3 : (∑ y₁ : Y, ∑ y₂ : Y, 2 * u y₁ * u y₂) = 2 * bhattacharyyaCoeff W 0 1 ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsu]
          ring
        simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [h1, h2, h3]
        ring

/-- Arıkan's lower Bhattacharyya polarization function $L_0(x) = x \sqrt{2 - x^2}$. -/
def polarBhattacharyyaLower (x : ℝ) : ℝ :=
  x * Real.sqrt (2 - x ^ 2)

/-- Definitional expansion of `InformationTheory.polarBhattacharyyaLower`. -/
theorem polarBhattacharyyaLower_def (x : ℝ) :
    polarBhattacharyyaLower x = x * Real.sqrt (2 - x ^ 2) :=
  (rfl)

/-- `polarBhattacharyyaLower 0 = 0`. -/
@[simp, grind =]
theorem polarBhattacharyyaLower_zero : polarBhattacharyyaLower 0 = 0 := by
  simp [polarBhattacharyyaLower_def]

/-- `polarBhattacharyyaLower 1 = 1`. -/
@[simp, grind =]
theorem polarBhattacharyyaLower_one : polarBhattacharyyaLower 1 = 1 := by
  simp [polarBhattacharyyaLower_def]
  norm_num

/-- `polarBhattacharyyaLower x` is nonnegative for `0 ≤ x`. -/
theorem polarBhattacharyyaLower_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ polarBhattacharyyaLower x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

/-- `polarBhattacharyyaLower x ≤ 1` for `x ∈ [0, 1]`. -/
theorem polarBhattacharyyaLower_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    polarBhattacharyyaLower x ≤ 1 := by
  rw [polarBhattacharyyaLower_def]
  have h2 : 0 ≤ 2 - x ^ 2 := by nlinarith
  have hsq : (x * Real.sqrt (2 - x ^ 2)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2]
    nlinarith [sq_nonneg (1 - x ^ 2)]
  nlinarith [mul_nonneg hx0 (Real.sqrt_nonneg (2 - x ^ 2))]

/-- `polarBhattacharyyaLower` is monotone on `[0, 1]`. -/
theorem polarBhattacharyyaLower_mono {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    polarBhattacharyyaLower x ≤ polarBhattacharyyaLower y := by
  rw [polarBhattacharyyaLower_def, polarBhattacharyyaLower_def]
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hy0 : 0 ≤ y := hx0.trans hxy
  have h2x : 0 ≤ 2 - x ^ 2 := by nlinarith
  have h2y : 0 ≤ 2 - y ^ 2 := by nlinarith
  have hsq : (x * Real.sqrt (2 - x ^ 2)) ^ 2 ≤ (y * Real.sqrt (2 - y ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2x, mul_pow, Real.sq_sqrt h2y]
    nlinarith [sq_nonneg y, sq_nonneg x, mul_nonneg (sub_nonneg.mpr (by nlinarith : x ^ 2 ≤ y ^ 2))
      (by nlinarith : 0 ≤ 2 - x ^ 2 - y ^ 2)]
  nlinarith [mul_nonneg hx0 (Real.sqrt_nonneg (2 - x ^ 2)),
    mul_nonneg hy0 (Real.sqrt_nonneg (2 - y ^ 2))]

private lemma sum_sqrt_sq_add_sq_ge {α : Type*} (S : Finset α) (x y : α → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hy : ∀ i ∈ S, 0 ≤ y i) :
    Real.sqrt ((∑ i ∈ S, x i) ^ 2 + (∑ i ∈ S, y i) ^ 2) ≤
      ∑ i ∈ S, Real.sqrt (x i ^ 2 + y i ^ 2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)
    have hys : ∀ i ∈ s, 0 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hbase : Real.sqrt ((x a + ∑ i ∈ s, x i) ^ 2 + (y a + ∑ i ∈ s, y i) ^ 2) ≤
        Real.sqrt (x a ^ 2 + y a ^ 2) +
          Real.sqrt ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2) := by
      refine Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) |>.mpr ?_
      have hcs : x a * ∑ i ∈ s, x i + y a * ∑ i ∈ s, y i ≤
          Real.sqrt (x a ^ 2 + y a ^ 2) *
            Real.sqrt ((∑ i ∈ s, x i) ^ 2 + (∑ i ∈ s, y i) ^ 2) := by
        rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact Real.le_sqrt_of_sq_le
          (by nlinarith [sq_nonneg (x a * ∑ i ∈ s, y i - y a * ∑ i ∈ s, x i)])
      rw [add_sq (Real.sqrt (x a ^ 2 + y a ^ 2)),
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      linarith
    exact hbase.trans (add_le_add le_rfl (ih hxs hys))

/-- Lower Bhattacharyya bound for the up-polarized channel:
$Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0)$. -/
theorem polarBhattacharyyaLower_le_polarUpChannel {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    polarBhattacharyyaLower (bhattacharyyaCoeff W 0 1) ≤
      bhattacharyyaCoeff (polarUpChannel W) 0 1 := by
  let Z : ℝ := bhattacharyyaCoeff W 0 1
  have hZ0 : 0 ≤ Z := bhattacharyyaCoeff_nonneg W 0 1
  have hZ1 : Z ≤ 1 := bhattacharyyaCoeff_le_one W 0 1
  have h1Z : 0 ≤ 1 - Z ^ 2 := by nlinarith
  have h2Z : 0 ≤ 2 - Z ^ 2 := by nlinarith
  let a : Y → ℝ := fun y ↦ (W 0 y).toReal
  let b : Y → ℝ := fun y ↦ (W 1 y).toReal
  let s : Y → ℝ := fun y ↦ a y + b y
  let u : Y → ℝ := fun y ↦ Real.sqrt (a y * b y)
  let d : Y → ℝ := fun y ↦ |a y - b y|
  have ha_nn : ∀ y, 0 ≤ a y := fun _ ↦ ENNReal.toReal_nonneg
  have hb_nn : ∀ y, 0 ≤ b y := fun _ ↦ ENNReal.toReal_nonneg
  have hs_nn : ∀ y, 0 ≤ s y := fun y ↦ add_nonneg (ha_nn y) (hb_nn y)
  have hu_nn : ∀ y, 0 ≤ u y := fun _ ↦ Real.sqrt_nonneg _
  have hd_nn : ∀ y, 0 ≤ d y := fun _ ↦ abs_nonneg _
  have hsa : ∑ y : Y, a y = 1 := PMF.sum_toReal_eq_one (W 0)
  have hsb : ∑ y : Y, b y = 1 := PMF.sum_toReal_eq_one (W 1)
  have hss : ∑ y : Y, s y = 2 := by
    change ∑ y : Y, (a y + b y) = 2
    rw [Finset.sum_add_distrib, hsa, hsb]
    norm_num
  have hsu : ∑ y : Y, u y = Z := (bhattacharyyaCoeff_def W 0 1).symm
  have hpt : ∀ y₁ y₂ : Y,
      Real.sqrt ((polarUpChannel W 0 (y₁, y₂)).toReal *
        (polarUpChannel W 1 (y₁, y₂)).toReal) =
        (1 / 2 : ℝ) * Real.sqrt ((u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2) := fun y₁ y₂ ↦ by
    simp only [toReal_polarUpChannel_apply, zero_add]
    rw [show (1 : ZMod 2) + 1 = 0 by decide]
    have hu₁_sq : u y₁ ^ 2 = a y₁ * b y₁ := Real.sq_sqrt (mul_nonneg (ha_nn y₁) (hb_nn y₁))
    have hu₂_sq : u y₂ ^ 2 = a y₂ * b y₂ := Real.sq_sqrt (mul_nonneg (ha_nn y₂) (hb_nn y₂))
    have hd₂_sq : d y₂ ^ 2 = (a y₂ - b y₂) ^ 2 := sq_abs _
    have hprod_eq : ((1 / 2 : ℝ) * (a y₁ * a y₂ + b y₁ * b y₂)) *
        ((1 / 2 : ℝ) * (b y₁ * a y₂ + a y₁ * b y₂)) =
        (1 / 2 : ℝ) ^ 2 * ((u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2) := by
      have h1 : (u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2 =
          u y₁ ^ 2 * d y₂ ^ 2 + u y₂ ^ 2 * s y₁ ^ 2 := by ring
      rw [h1, hu₁_sq, hu₂_sq, hd₂_sq]
      dsimp [s]
      ring
    rw [hprod_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
  have hinner : ∀ y₂ : Y,
      Real.sqrt ((Z * s y₂) ^ 2 + (2 * Real.sqrt (1 - Z ^ 2) * u y₂) ^ 2) ≤
        ∑ y₁ : Y, Real.sqrt ((u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2) := fun y₂ ↦ by
    have hcs := sum_sqrt_sq_add_sq_ge Finset.univ (fun y₁ ↦ u y₁ * d y₂) (fun y₁ ↦ u y₂ * s y₁)
      (fun y₁ _ ↦ mul_nonneg (hu_nn y₁) (hd_nn y₂)) (fun y₁ _ ↦ mul_nonneg (hu_nn y₂) (hs_nn y₁))
    have hlhs : (∑ y₁ : Y, u y₁ * d y₂) ^ 2 + (∑ y₁ : Y, u y₂ * s y₁) ^ 2 =
        (Z * s y₂) ^ 2 + (2 * Real.sqrt (1 - Z ^ 2) * u y₂) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsu, hss]
      have hu₂_sq : u y₂ ^ 2 = a y₂ * b y₂ := Real.sq_sqrt (mul_nonneg (ha_nn y₂) (hb_nn y₂))
      have hd₂_sq : d y₂ ^ 2 = (a y₂ - b y₂) ^ 2 := sq_abs _
      simp_rw [mul_pow, Real.sq_sqrt h1Z]
      have hsd : s y₂ ^ 2 - d y₂ ^ 2 = 4 * u y₂ ^ 2 := by
        rw [hd₂_sq, hu₂_sq]
        dsimp [s]
        ring
      nlinarith
    rwa [hlhs] at hcs
  have houter : 2 * polarBhattacharyyaLower Z ≤
      ∑ y₂ : Y, Real.sqrt ((Z * s y₂) ^ 2 + (2 * Real.sqrt (1 - Z ^ 2) * u y₂) ^ 2) := by
    have hcs := sum_sqrt_sq_add_sq_ge Finset.univ (fun y₂ ↦ Z * s y₂)
      (fun y₂ ↦ 2 * Real.sqrt (1 - Z ^ 2) * u y₂)
      (fun y₂ _ ↦ mul_nonneg hZ0 (hs_nn y₂))
      (fun y₂ _ ↦ mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hu_nn y₂))
    have hlhs : (∑ y₂ : Y, Z * s y₂) ^ 2 + (∑ y₂ : Y, 2 * Real.sqrt (1 - Z ^ 2) * u y₂) ^ 2 =
        (2 * polarBhattacharyyaLower Z) ^ 2 := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hss, hsu, polarBhattacharyyaLower_def]
      simp_rw [mul_pow, Real.sq_sqrt h1Z, Real.sq_sqrt h2Z]
      ring
    rw [hlhs, Real.sqrt_sq (mul_nonneg (by norm_num) (polarBhattacharyyaLower_nonneg hZ0))] at hcs
    exact hcs
  calc
    polarBhattacharyyaLower Z
      = (1 / 2 : ℝ) * (2 * polarBhattacharyyaLower Z) := by ring
    _ ≤ (1 / 2 : ℝ) *
          ∑ y₂ : Y, Real.sqrt ((Z * s y₂) ^ 2 + (2 * Real.sqrt (1 - Z ^ 2) * u y₂) ^ 2) :=
        mul_le_mul_of_nonneg_left houter (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ y₂ : Y, ∑ y₁ : Y,
          Real.sqrt ((u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₂ _ ↦ hinner y₂) (by norm_num)
    _ = ∑ y₁ : Y, ∑ y₂ : Y,
          (1 / 2 : ℝ) * Real.sqrt ((u y₁ * d y₂) ^ 2 + (u y₂ * s y₁) ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = bhattacharyyaCoeff (polarUpChannel W) 0 1 := by
        rw [bhattacharyyaCoeff_def, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        exact Finset.sum_congr rfl fun y₂ _ ↦ (hpt y₁ y₂).symm

end BhattacharyyaBounds

/-! ### 5. One-step bit-error probability polarization relations -/

section ErrorProbBounds

private lemma min_polarUp_real {a₁ b₁ a₂ b₂ : ℝ} :
    min (a₁ * a₂ + b₁ * b₂) (b₁ * a₂ + a₁ * b₂) =
      min a₁ b₁ * max a₂ b₂ + max a₁ b₁ * min a₂ b₂ := by
  rcases le_total a₁ b₁ with h₁ | h₁ <;> rcases le_total a₂ b₂ with h₂ | h₂
  · rw [min_eq_left h₁, max_eq_right h₁, min_eq_left h₂, max_eq_right h₂,
      min_eq_right (by nlinarith)]
    ring
  · rw [min_eq_left h₁, max_eq_right h₁, min_eq_right h₂, max_eq_left h₂,
      min_eq_left (by nlinarith)]
  · rw [min_eq_right h₁, max_eq_left h₁, min_eq_left h₂, max_eq_right h₂,
      min_eq_left (by nlinarith)]
    ring
  · rw [min_eq_right h₁, max_eq_left h₁, min_eq_right h₂, max_eq_left h₂,
      min_eq_right (by nlinarith)]

/-- Exact bit-error probability of the up-polarized channel:
$P_e(W^0) = 2 P_e(W) - 2 P_e(W)^2$. -/
theorem binaryErrorProb_polarUpChannel {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    binaryErrorProb (polarUpChannel W) =
      2 * binaryErrorProb W - 2 * binaryErrorProb W ^ 2 := by
  let a : Y → ℝ := fun y ↦ (W 0 y).toReal
  let b : Y → ℝ := fun y ↦ (W 1 y).toReal
  let m : Y → ℝ := fun y ↦ min (a y) (b y)
  let M : Y → ℝ := fun y ↦ max (a y) (b y)
  have hsum_m : ∑ y : Y, m y = 2 * binaryErrorProb W := by
    rw [binaryErrorProb_def]
    ring
  have hsum_M : ∑ y : Y, M y = 2 - 2 * binaryErrorProb W := by
    have hpt : ∀ y : Y, M y = a y + b y - m y := fun y ↦ by
      dsimp [m, M]
      linarith [min_add_max (a y) (b y)]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (∑ y : Y, (W 0 y).toReal) + (∑ y : Y, (W 1 y).toReal) - ∑ y : Y, m y =
      2 - 2 * binaryErrorProb W
    rw [PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1), hsum_m]
    ring
  have hpt : ∀ y₁ y₂ : Y,
      min (polarUpChannel W 0 (y₁, y₂)).toReal (polarUpChannel W 1 (y₁, y₂)).toReal =
        (1 / 2 : ℝ) * (m y₁ * M y₂ + M y₁ * m y₂) := fun y₁ y₂ ↦ by
    simp only [toReal_polarUpChannel_apply, zero_add]
    rw [show (1 : ZMod 2) + 1 = 0 by decide,
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    exact min_polarUp_real
  rw [binaryErrorProb_def, Fintype.sum_prod_type]
  simp_rw [hpt, mul_add, Finset.sum_add_distrib]
  have hsum1 : (∑ x : Y, ∑ x_1 : Y, 1 / 2 * (m x * M x_1)) =
      (1 / 2 : ℝ) * ((2 * binaryErrorProb W) * (2 - 2 * binaryErrorProb W)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_m, hsum_M]
  have hsum2 : (∑ x : Y, ∑ x_1 : Y, 1 / 2 * (M x * m x_1)) =
      (1 / 2 : ℝ) * ((2 - 2 * binaryErrorProb W) * (2 * binaryErrorProb W)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_m, hsum_M]
  rw [hsum1, hsum2]
  ring

/-- Twice the bit-error probability is bounded above by the Bhattacharyya parameter:
$2 P_e(W) \le Z(W)$. -/
theorem two_mul_binaryErrorProb_le_bhattacharyyaCoeff {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    2 * binaryErrorProb W ≤ bhattacharyyaCoeff W 0 1 := by
  rw [binaryErrorProb_def, bhattacharyyaCoeff_def]
  have hpt : ∀ y : Y,
      min (W 0 y).toReal (W 1 y).toReal ≤
        Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) := fun y ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  calc
    2 * ((1 / 2 : ℝ) * ∑ y : Y, min (W 0 y).toReal (W 1 y).toReal)
      = ∑ y : Y, min (W 0 y).toReal (W 1 y).toReal := by ring
    _ ≤ ∑ y : Y, Real.sqrt ((W 0 y).toReal * (W 1 y).toReal) :=
        Finset.sum_le_sum fun y _ ↦ hpt y

/-- Lower bound relating bit-error probability and Bhattacharyya parameter:
$1 - \sqrt{1 - Z(W)^2} \le 2 P_e(W)$. -/
theorem one_sub_sqrt_le_two_mul_binaryErrorProb {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    1 - Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) ≤ 2 * binaryErrorProb W := by
  let a : Y → ℝ := fun y ↦ (W 0 y).toReal
  let b : Y → ℝ := fun y ↦ (W 1 y).toReal
  let m : Y → ℝ := fun y ↦ min (a y) (b y)
  let M : Y → ℝ := fun y ↦ max (a y) (b y)
  have hm_nn : ∀ y : Y, 0 ≤ m y := fun y ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM_nn : ∀ y : Y, 0 ≤ M y := fun y ↦ le_max_of_le_left ENNReal.toReal_nonneg
  have hsum_m : ∑ y : Y, m y = 2 * binaryErrorProb W := by
    rw [binaryErrorProb_def]
    ring
  have hsum_M : ∑ y : Y, M y = 2 - 2 * binaryErrorProb W := by
    have hpt : ∀ y : Y, M y = a y + b y - m y := fun y ↦ by
      dsimp [m, M]
      linarith [min_add_max (a y) (b y)]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (∑ y : Y, (W 0 y).toReal) + (∑ y : Y, (W 1 y).toReal) - ∑ y : Y, m y =
      2 - 2 * binaryErrorProb W
    rw [PMF.sum_toReal_eq_one (W 0), PMF.sum_toReal_eq_one (W 1), hsum_m]
    ring
  have hZ_eq : bhattacharyyaCoeff W 0 1 =
      ∑ y : Y, Real.sqrt (m y) * Real.sqrt (M y) := by
    rw [bhattacharyyaCoeff_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Real.sqrt_mul (hm_nn y), min_mul_max]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y)
    (fun y ↦ Real.sqrt (m y)) (fun y ↦ Real.sqrt (M y))
  have hm_sq : (∑ y : Y, Real.sqrt (m y) ^ 2) = 2 * binaryErrorProb W := by
    rw [← hsum_m]
    exact Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hm_nn y)
  have hM_sq : (∑ y : Y, Real.sqrt (M y) ^ 2) = 2 - 2 * binaryErrorProb W := by
    rw [← hsum_M]
    exact Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hM_nn y)
  rw [← hZ_eq, hm_sq, hM_sq] at hcs
  have hsq_le : (1 - 2 * binaryErrorProb W) ^ 2 ≤ 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by
    linarith
  have hle_sqrt : 1 - 2 * binaryErrorProb W ≤
      Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) :=
    Real.le_sqrt_of_sq_le hsq_le
  linarith

/-- Lower bit-error bound for the down-polarized channel:
$2 P_e(W)^2 \le P_e(W^1)$. -/
theorem binaryErrorProb_polarDownChannel_ge {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    2 * binaryErrorProb W ^ 2 ≤ binaryErrorProb (polarDownChannel W) := by
  let m : Y → ℝ := fun y ↦ min (W 0 y).toReal (W 1 y).toReal
  have hm_nn : ∀ y : Y, 0 ≤ m y := fun _ ↦ le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsum_m : ∑ y : Y, m y = 2 * binaryErrorProb W := by
    rw [binaryErrorProb_def]
    ring
  have hpt : ∀ y₁ y₂ : Y,
      m y₁ * m y₂ ≤
        ∑ u₁ : ZMod 2,
          min (polarDownChannel W 0 (y₁, y₂, u₁)).toReal
            (polarDownChannel W 1 (y₁, y₂, u₁)).toReal := fun y₁ y₂ ↦ by
    rw [sum_zmod2_eq]
    simp only [toReal_polarDownChannel_apply, add_zero, zero_add]
    rw [show (1 : ZMod 2) + 1 = 0 by decide,
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h0 : m y₁ * m y₂ ≤
        min ((W 0 y₁).toReal * (W 0 y₂).toReal) ((W 1 y₁).toReal * (W 1 y₂).toReal) :=
      le_min
        (mul_le_mul (min_le_left _ _) (min_le_left _ _) (hm_nn y₂) ENNReal.toReal_nonneg)
        (mul_le_mul (min_le_right _ _) (min_le_right _ _) (hm_nn y₂) ENNReal.toReal_nonneg)
    have h1 : m y₁ * m y₂ ≤
        min ((W 1 y₁).toReal * (W 0 y₂).toReal) ((W 0 y₁).toReal * (W 1 y₂).toReal) :=
      le_min
        (mul_le_mul (min_le_right _ _) (min_le_left _ _) (hm_nn y₂) ENNReal.toReal_nonneg)
        (mul_le_mul (min_le_left _ _) (min_le_right _ _) (hm_nn y₂) ENNReal.toReal_nonneg)
    linarith
  calc
    2 * binaryErrorProb W ^ 2
      = (1 / 2 : ℝ) * (2 * binaryErrorProb W * (2 * binaryErrorProb W)) := by ring
    _ = (1 / 2 : ℝ) * ∑ y₁ : Y, ∑ y₂ : Y, m y₁ * m y₂ := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum_m]
    _ ≤ (1 / 2 : ℝ) * ∑ y₁ : Y, ∑ y₂ : Y, ∑ u₁ : ZMod 2,
          min (polarDownChannel W 0 (y₁, y₂, u₁)).toReal
            (polarDownChannel W 1 (y₁, y₂, u₁)).toReal :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y₁ _ ↦
          Finset.sum_le_sum fun y₂ _ ↦ hpt y₁ y₂) (by norm_num)
    _ = binaryErrorProb (polarDownChannel W) := by
        rw [binaryErrorProb_def, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Fintype.sum_prod_type]

/-- Upper bit-error bound for the down-polarized channel in terms of Bhattacharyya parameter:
$P_e(W^1) \le \frac{1}{2} Z(W)^2$. -/
theorem binaryErrorProb_polarDownChannel_le {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    binaryErrorProb (polarDownChannel W) ≤ (1 / 2 : ℝ) * bhattacharyyaCoeff W 0 1 ^ 2 := by
  have h1 := two_mul_binaryErrorProb_le_bhattacharyyaCoeff (polarDownChannel W)
  rw [bhattacharyyaCoeff_polarDownChannel] at h1
  linarith

/-- One-step bit-error upper bound for the down-polarized channel in terms of $P_e(W)$:
$2 P_e(W^1) \le 1 - (1 - 2 P_e(W))^2$. -/
theorem binaryErrorProb_polarDownChannel_le_upBound {Y : Type*} [Fintype Y]
    (W : DiscreteChannel (ZMod 2) Y) :
    2 * binaryErrorProb (polarDownChannel W) ≤ 1 - (1 - 2 * binaryErrorProb W) ^ 2 := by
  have hZ := bhattacharyyaCoeff_nonneg W 0 1
  have hZ1 := bhattacharyyaCoeff_le_one W 0 1
  have hsub : 0 ≤ 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by nlinarith
  have hpe_le : 1 - Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) ≤ 2 * binaryErrorProb W :=
    one_sub_sqrt_le_two_mul_binaryErrorProb W
  have hsqrt : 1 - 2 * binaryErrorProb W ≤ Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) := by
    linarith
  have hsq : (1 - 2 * binaryErrorProb W) ^ 2 ≤ 1 - bhattacharyyaCoeff W 0 1 ^ 2 := by
    calc
      (1 - 2 * binaryErrorProb W) ^ 2
        ≤ Real.sqrt (1 - bhattacharyyaCoeff W 0 1 ^ 2) ^ 2 :=
          sq_le_sq'
            (by linarith [binaryErrorProb_le_half W,
              Real.sqrt_nonneg (1 - bhattacharyyaCoeff W 0 1 ^ 2)])
            hsqrt
      _ = 1 - bhattacharyyaCoeff W 0 1 ^ 2 := Real.sq_sqrt hsub
  have hpe1 := binaryErrorProb_polarDownChannel_le W
  linarith

end ErrorProbBounds

end InformationTheory

end
