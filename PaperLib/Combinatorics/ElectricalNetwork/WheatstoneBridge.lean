/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.ImpedanceComposition
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Five-Edge Wheatstone Bridge Impedance and Subnetwork Substitution

Exact two-terminal linear impedance of the five-edge Wheatstone bridge over an arbitrary field `K`,
the unbalanced special Wheatstone impedance-multiplier bridge realizing `(zb / r₀) ^ 2 * zL` (for
`r₀ ≠ 0` and `(2 : K) ≠ 0`), and simultaneous five-arm subnetwork substitution into the Wheatstone
bridge topology.

## Main declarations

- `ElectricalNetwork.ImpedanceNetwork.wheatstoneNum`,
  `ImpedanceNetwork.wheatstoneDenom`, `ImpedanceNetwork.wheatstoneBridge`,
  `ImpedanceNetwork.linearImpedance_wheatstoneBridge`,
  `ImpedanceNetwork.linearImpedance_specialWheatstoneBridge`: five-edge Wheatstone bridge impedance
  formula and special `(zb / r₀) ^ 2 * zL` multiplier identity.
- `ElectricalNetwork.ImpedanceNetwork.WheatstoneInt`,
  `ImpedanceNetwork.instDecidableEqWheatstoneInt`,
  `ImpedanceNetwork.instFiniteWheatstoneInt`, `ImpedanceNetwork.wheatstoneSubst`,
  `ImpedanceNetwork.wheatstoneSubst_src`, `ImpedanceNetwork.wheatstoneSubst_dst`,
  `ImpedanceNetwork.wheatstoneSubst_imp`,
  `ImpedanceNetwork.LinearImpedance.wheatstoneSubst`: five-arm subnetwork substitution into the
  Wheatstone bridge and preservation of linear impedance.

## References

* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace ElectricalNetwork

namespace ImpedanceNetwork

universe w

section Wheatstone

variable {K : Type w}

/-- Numerator polynomial of the five-edge Wheatstone bridge impedance:
`z₁ z₂ z₃ + z₁ z₂ z₄ + z₁ z₃ z₄ + z₂ z₃ z₄ + zL (z₁ + z₃) (z₂ + z₄)`. -/
def wheatstoneNum [Ring K] (z₁ z₂ z₃ z₄ zL : K) : K :=
  z₁ * z₂ * z₃ + z₁ * z₂ * z₄ + z₁ * z₃ * z₄ + z₂ * z₃ * z₄ + zL * (z₁ + z₃) * (z₂ + z₄)

theorem wheatstoneNum_def [Ring K] (z₁ z₂ z₃ z₄ zL : K) :
    wheatstoneNum z₁ z₂ z₃ z₄ zL =
      z₁ * z₂ * z₃ + z₁ * z₂ * z₄ + z₁ * z₃ * z₄ + z₂ * z₃ * z₄ +
        zL * (z₁ + z₃) * (z₂ + z₄) := by rfl

/-- Denominator polynomial of the five-edge Wheatstone bridge impedance:
`(z₁ + z₂) (z₃ + z₄) + zL (z₁ + z₂ + z₃ + z₄)`. -/
def wheatstoneDenom [Ring K] (z₁ z₂ z₃ z₄ zL : K) : K :=
  (z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄)

theorem wheatstoneDenom_def [Ring K] (z₁ z₂ z₃ z₄ zL : K) :
    wheatstoneDenom z₁ z₂ z₃ z₄ zL =
      (z₁ + z₂) * (z₃ + z₄) + zL * (z₁ + z₂ + z₃ + z₄) := by rfl

/-- The five-edge Wheatstone bridge on `Fin 4` with `source = 0`, `sink = 3`, bridge arms
`0 → 1` (`z₁`), `0 → 2` (`z₂`), `1 → 3` (`z₃`), `2 → 3` (`z₄`), and cross-arm `1 → 2` (`zL`). -/
def wheatstoneBridge (z₁ z₂ z₃ z₄ zL : K) : ImpedanceNetwork (Fin 4) (Fin 5) K where
  src | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1
  dst | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2
  imp | 0 => z₁ | 1 => z₂ | 2 => z₃ | 3 => z₄ | 4 => zL
  source := 0; sink := 3; source_ne_sink := by decide

@[simp, grind =] theorem wheatstoneBridge_source (z₁ z₂ z₃ z₄ zL : K) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).source = 0 := by rfl

@[simp, grind =] theorem wheatstoneBridge_sink (z₁ z₂ z₃ z₄ zL : K) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).sink = 3 := by rfl

@[simp, grind =] theorem wheatstoneBridge_src (z₁ z₂ z₃ z₄ zL : K) (e : Fin 5) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).src e =
      match e with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1 := by fin_cases e <;> rfl

@[simp, grind =] theorem wheatstoneBridge_dst (z₁ z₂ z₃ z₄ zL : K) (e : Fin 5) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).dst e =
      match e with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 2 := by fin_cases e <;> rfl

@[simp, grind =] theorem wheatstoneBridge_imp (z₁ z₂ z₃ z₄ zL : K) (e : Fin 5) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).imp e =
      match e with | 0 => z₁ | 1 => z₂ | 2 => z₃ | 3 => z₄ | 4 => zL := by fin_cases e <;> rfl

/-- Exact two-terminal impedance formula for the Wheatstone bridge whenever
`wheatstoneDenom z₁ z₂ z₃ z₄ zL ≠ 0`. -/
theorem linearImpedance_wheatstoneBridge [Field K] {z₁ z₂ z₃ z₄ zL : K}
    (hdenom : wheatstoneDenom z₁ z₂ z₃ z₄ zL ≠ 0) :
    (wheatstoneBridge z₁ z₂ z₃ z₄ zL).LinearImpedance
      (wheatstoneNum z₁ z₂ z₃ z₄ zL / wheatstoneDenom z₁ z₂ z₃ z₄ zL) := by
  rw [linearImpedance_iff]
  let D : K := wheatstoneDenom z₁ z₂ z₃ z₄ zL; let N : K := wheatstoneNum z₁ z₂ z₃ z₄ zL
  have hD : D ≠ 0 := hdenom
  refine ⟨?_, fun α φ i hflow ↦ ?_⟩
  · let i₂ : K := (z₄ * (z₁ + z₂) + zL * (z₂ + z₄)) / D
    let i₃ : K := 1 - i₂; let i₄ : K := (z₂ * z₃ - z₁ * z₄) / D
    let i₀ : K := i₂ + i₄; let i₁ : K := i₃ - i₄
    let φ : Fin 4 → K | 0 => N / D | 1 => i₂ * z₃ | 2 => i₃ * z₄ | 3 => 0
    let i : Fin 5 → K | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄
    refine ⟨φ, i, (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ ?_, fun v ↦ ?_⟩⟩
    · fin_cases e
      · simp only [wheatstoneBridge_imp, wheatstoneBridge_src, wheatstoneBridge_dst]
        dsimp [φ, i, i₀, i₂, i₄]; field_simp [hD]; simp only [N, wheatstoneNum_def]; ring
      · simp only [wheatstoneBridge_imp, wheatstoneBridge_src, wheatstoneBridge_dst]
        dsimp [φ, i, i₁, i₂, i₃, i₄]; field_simp [hD]
        simp only [N, D, wheatstoneNum_def, wheatstoneDenom_def]; ring
      · simp [φ, i]
      · simp [φ, i]
      · simp only [wheatstoneBridge_imp, wheatstoneBridge_src, wheatstoneBridge_dst]
        dsimp [φ, i, i₂, i₃, i₄]; field_simp [hD]; simp only [D, wheatstoneDenom_def]; ring
    · fin_cases v <;> simp [edgeDiv_def, Fin.sum_univ_five, i, i₀, i₁, i₂, i₃]
  · obtain ⟨hohm, hkcl⟩ := (isFlowState_iff _ _ _ _).mp hflow
    have ho0 : i 0 * z₁ = φ 0 - φ 1 := by simpa using hohm 0
    have ho1 : i 1 * z₂ = φ 0 - φ 2 := by simpa using hohm 1
    have ho2 : i 2 * z₃ = φ 1 - φ 3 := by simpa using hohm 2
    have ho3 : i 3 * z₄ = φ 2 - φ 3 := by simpa using hohm 3
    have ho4 : i 4 * zL = φ 1 - φ 2 := by simpa using hohm 4
    have hk0 : i 0 + i 1 = α := by simpa [edgeDiv_def, Fin.sum_univ_five] using hkcl 0
    have hk1 : i 2 + i 4 - i 0 = 0 := by simpa [edgeDiv_def, Fin.sum_univ_five] using hkcl 1
    have hk2 : i 3 - (i 1 + i 4) = 0 := by simpa [edgeDiv_def, Fin.sum_univ_five] using hkcl 2
    have hf0 : φ 0 - φ 3 = i 2 * (z₁ + z₃) + i 4 * z₁ := by linear_combination -ho0 - ho2 - z₁ * hk1
    have hf1 : φ 0 - φ 3 = (α - i 2) * (z₂ + z₄) - i 4 * z₂ := by
      linear_combination -ho1 - ho3 - z₂ * hk2 + (z₂ + z₄) * (hk0 + hk1 + hk2)
    have hf4 : i 2 * (z₃ + z₄) - i 4 * zL = α * z₄ := by
      linear_combination ho2 - ho3 - ho4 + z₄ * (hk0 + hk1 + hk2)
    let A : K := z₂ * (z₃ + z₄) + zL * (z₂ + z₄)
    let B : K := z₁ * (z₃ + z₄) + zL * (z₁ + z₃); let C : K := z₂ * z₃ - z₁ * z₄
    have hmul : (φ 0 - φ 3) * D = α * N := by
      have hcomb : A * (φ 0 - φ 3) + B * (φ 0 - φ 3) =
          A * (i 2 * (z₁ + z₃) + i 4 * z₁) + B * ((α - i 2) * (z₂ + z₄) - i 4 * z₂) -
            C * (i 2 * (z₃ + z₄) - i 4 * zL - α * z₄) := by
        linear_combination A * hf0 + B * hf1 + C * hf4
      have hL : A * (φ 0 - φ 3) + B * (φ 0 - φ 3) = (φ 0 - φ 3) * D := by
        simp only [A, B, D, wheatstoneDenom_def]; ring
      have hR : A * (i 2 * (z₁ + z₃) + i 4 * z₁) + B * ((α - i 2) * (z₂ + z₄) - i 4 * z₂) -
            C * (i 2 * (z₃ + z₄) - i 4 * zL - α * z₄) = α * N := by
        simp only [A, B, C, N, wheatstoneNum_def]; ring
      rw [← hL, hcomb, hR]
    simp only [wheatstoneBridge_source, wheatstoneBridge_sink]
    exact (eq_div_of_mul_eq hD hmul).trans (mul_div_assoc α N D)

/-- Wheatstone impedance multiplier: with bridge arms `r₀ + zb`, `r₀ - zb`, `zb - r₀`,
`-zb - r₀` and load `zL` (`r₀ ≠ 0`, `2 ≠ 0`), the network realizes `(zb / r₀) ^ 2 * zL`. -/
theorem linearImpedance_specialWheatstoneBridge [Field K] {r₀ zb zL : K}
    (hr₀ : r₀ ≠ 0) (h2 : (2 : K) ≠ 0) :
    (wheatstoneBridge (r₀ + zb) (r₀ - zb) (zb - r₀) (-zb - r₀) zL).LinearImpedance
      ((zb / r₀) ^ 2 * zL) := by
  have hD : wheatstoneDenom (r₀ + zb) (r₀ - zb) (zb - r₀) (-zb - r₀) zL = -(4 * r₀ ^ 2) := by
    rw [wheatstoneDenom_def]; ring
  have hN : wheatstoneNum (r₀ + zb) (r₀ - zb) (zb - r₀) (-zb - r₀) zL = -(4 * zb ^ 2 * zL) := by
    rw [wheatstoneNum_def]; ring
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hne : wheatstoneDenom (r₀ + zb) (r₀ - zb) (zb - r₀) (-zb - r₀) zL ≠ 0 := by
    rw [hD]; exact neg_ne_zero.mpr (mul_ne_zero h4 (pow_ne_zero 2 hr₀))
  have hlin := linearImpedance_wheatstoneBridge hne
  rwa [hD, hN, show -(4 * zb ^ 2 * zL) / -(4 * r₀ ^ 2) = (zb / r₀) ^ 2 * zL by
    field_simp [h4, hr₀]] at hlin

end Wheatstone

/-- Internal vertex type aggregating the interior vertices of five subnetworks in a Wheatstone
bridge substitution. -/
inductive WheatstoneInt {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K : Type*}
    (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) where
  | arm0 (w : {v : V₀ // v ≠ N₀.source ∧ v ≠ N₀.sink})
  | arm1 (w : {v : V₁ // v ≠ N₁.source ∧ v ≠ N₁.sink})
  | arm2 (w : {v : V₂ // v ≠ N₂.source ∧ v ≠ N₂.sink})
  | arm3 (w : {v : V₃ // v ≠ N₃.source ∧ v ≠ N₃.sink})
  | arm4 (w : {v : V₄ // v ≠ N₄.source ∧ v ≠ N₄.sink})

/-- Decidable equality on `WheatstoneInt`. -/
instance instDecidableEqWheatstoneInt {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K : Type*}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) : DecidableEq (WheatstoneInt N₀ N₁ N₂ N₃ N₄)
  | .arm0 a, .arm0 b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .arm1 a, .arm1 b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .arm2 a, .arm2 b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .arm3 a, .arm3 b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .arm4 a, .arm4 b => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩
  | .arm0 _, .arm1 _ | .arm0 _, .arm2 _ | .arm0 _, .arm3 _ | .arm0 _, .arm4 _
  | .arm1 _, .arm0 _ | .arm1 _, .arm2 _ | .arm1 _, .arm3 _ | .arm1 _, .arm4 _
  | .arm2 _, .arm0 _ | .arm2 _, .arm1 _ | .arm2 _, .arm3 _ | .arm2 _, .arm4 _
  | .arm3 _, .arm0 _ | .arm3 _, .arm1 _ | .arm3 _, .arm2 _ | .arm3 _, .arm4 _
  | .arm4 _, .arm0 _ | .arm4 _, .arm1 _ | .arm4 _, .arm2 _ | .arm4 _, .arm3 _ =>
    isFalse (fun e ↦ by cases e)

/-- Finite instance for `WheatstoneInt`. -/
instance instFiniteWheatstoneInt {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K : Type*}
    [Finite V₀] [Finite V₁] [Finite V₂] [Finite V₃] [Finite V₄]
    (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) : Finite (WheatstoneInt N₀ N₁ N₂ N₃ N₄) := by
  let e : WheatstoneInt N₀ N₁ N₂ N₃ N₄ ≃
      ({v : V₀ // v ≠ N₀.source ∧ v ≠ N₀.sink} ⊕ {v : V₁ // v ≠ N₁.source ∧ v ≠ N₁.sink}) ⊕
      ({v : V₂ // v ≠ N₂.source ∧ v ≠ N₂.sink} ⊕ {v : V₃ // v ≠ N₃.source ∧ v ≠ N₃.sink} ⊕
      {v : V₄ // v ≠ N₄.source ∧ v ≠ N₄.sink}) :=
    { toFun | .arm0 w => .inl (.inl w) | .arm1 w => .inl (.inr w) | .arm2 w => .inr (.inl w)
            | .arm3 w => .inr (.inr (.inl w)) | .arm4 w => .inr (.inr (.inr w))
      invFun | .inl (.inl w) => .arm0 w | .inl (.inr w) => .arm1 w | .inr (.inl w) => .arm2 w
             | .inr (.inr (.inl w)) => .arm3 w | .inr (.inr (.inr w)) => .arm4 w
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with (w | w) | w | w | w <;> rfl }
  exact Finite.of_equiv _ e.symm

section WheatstoneSubst

/-- Substitute five subnetworks `N₀, N₁, N₂, N₃, N₄` into the five arms of a Wheatstone bridge
on `Fin 4` (`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`, `1 → 2`). -/
def wheatstoneSubst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*} {K : Type w}
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    ImpedanceNetwork (Fin 4 ⊕ WheatstoneInt N₀ N₁ N₂ N₃ N₄) (E₀ ⊕ E₁ ⊕ E₂ ⊕ E₃ ⊕ E₄) K where
  src := Sum.elim (fun e ↦ embedTwo N₀ 0 1 .arm0 (N₀.src e))
    (Sum.elim (fun e ↦ embedTwo N₁ 0 2 .arm1 (N₁.src e))
      (Sum.elim (fun e ↦ embedTwo N₂ 1 3 .arm2 (N₂.src e))
        (Sum.elim (fun e ↦ embedTwo N₃ 2 3 .arm3 (N₃.src e))
          (fun e ↦ embedTwo N₄ 1 2 .arm4 (N₄.src e)))))
  dst := Sum.elim (fun e ↦ embedTwo N₀ 0 1 .arm0 (N₀.dst e))
    (Sum.elim (fun e ↦ embedTwo N₁ 0 2 .arm1 (N₁.dst e))
      (Sum.elim (fun e ↦ embedTwo N₂ 1 3 .arm2 (N₂.dst e))
        (Sum.elim (fun e ↦ embedTwo N₃ 2 3 .arm3 (N₃.dst e))
          (fun e ↦ embedTwo N₄ 1 2 .arm4 (N₄.dst e)))))
  imp := Sum.elim N₀.imp (Sum.elim N₁.imp (Sum.elim N₂.imp (Sum.elim N₃.imp N₄.imp)))
  source := Sum.inl 0; sink := Sum.inl 3; source_ne_sink := Sum.inl_injective.ne (by decide)

@[simp, grind =] theorem wheatstoneSubst_source {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    [DecidableEq V₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).source = Sum.inl 0 := by rfl

@[simp, grind =] theorem wheatstoneSubst_sink {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    [DecidableEq V₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).sink = Sum.inl 3 := by rfl

@[simp, grind =] theorem wheatstoneSubst_src {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    [DecidableEq V₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).src =
      Sum.elim (fun e ↦ embedTwo N₀ 0 1 .arm0 (N₀.src e))
        (Sum.elim (fun e ↦ embedTwo N₁ 0 2 .arm1 (N₁.src e))
          (Sum.elim (fun e ↦ embedTwo N₂ 1 3 .arm2 (N₂.src e))
            (Sum.elim (fun e ↦ embedTwo N₃ 2 3 .arm3 (N₃.src e))
              (fun e ↦ embedTwo N₄ 1 2 .arm4 (N₄.src e))))) := by rfl

@[simp, grind =] theorem wheatstoneSubst_dst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    [DecidableEq V₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).dst =
      Sum.elim (fun e ↦ embedTwo N₀ 0 1 .arm0 (N₀.dst e))
        (Sum.elim (fun e ↦ embedTwo N₁ 0 2 .arm1 (N₁.dst e))
          (Sum.elim (fun e ↦ embedTwo N₂ 1 3 .arm2 (N₂.dst e))
            (Sum.elim (fun e ↦ embedTwo N₃ 2 3 .arm3 (N₃.dst e))
              (fun e ↦ embedTwo N₄ 1 2 .arm4 (N₄.dst e))))) := by rfl

@[simp, grind =] theorem wheatstoneSubst_imp {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃]
    [DecidableEq V₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).imp =
      Sum.elim N₀.imp (Sum.elim N₁.imp (Sum.elim N₂.imp (Sum.elim N₃.imp N₄.imp))) := by rfl

private lemma edgeDiv_wheatstoneSubst_inl {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [AddCommGroup K] [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₃] [DecidableEq V₄] [Fintype E₀] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    [Fintype E₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) (i : E₀ ⊕ E₁ ⊕ E₂ ⊕ E₃ ⊕ E₄ → K) (x : Fin 4) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (Sum.inl x) =
      ((if x = 0 then N₀.edgeDiv (i ∘ Sum.inl) N₀.source else 0) +
        (if x = 1 then N₀.edgeDiv (i ∘ Sum.inl) N₀.sink else 0)) +
      ((if x = 0 then N₁.edgeDiv (i ∘ Sum.inr ∘ Sum.inl) N₁.source else 0) +
        (if x = 2 then N₁.edgeDiv (i ∘ Sum.inr ∘ Sum.inl) N₁.sink else 0)) +
      ((if x = 1 then N₂.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) N₂.source else 0) +
        (if x = 3 then N₂.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) N₂.sink else 0)) +
      ((if x = 2 then N₃.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) N₃.source else 0) +
        (if x = 3 then N₃.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) N₃.sink else 0)) +
      ((if x = 1 then N₄.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) N₄.source else 0) +
        (if x = 2 then N₄.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) N₄.sink else 0))
    := by
  rw [edgeDiv_def]
  simp only [wheatstoneSubst, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    embedTwo_eq_inl_iff, add_sub_add_comm]
  rw [branchDiv_inl N₀ (by decide : (0 : Fin 4) ≠ 1),
    branchDiv_inl N₁ (by decide : (0 : Fin 4) ≠ 2),
    branchDiv_inl N₂ (by decide : (1 : Fin 4) ≠ 3),
    branchDiv_inl N₃ (by decide : (2 : Fin 4) ≠ 3),
    branchDiv_inl N₄ (by decide : (1 : Fin 4) ≠ 2)]; abel

private lemma edgeDiv_wheatstoneSubst_inr {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*}
    {K : Type w} [AddCommGroup K] [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    [DecidableEq V₃] [DecidableEq V₄] [Fintype E₀] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    [Fintype E₄] (N₀ : ImpedanceNetwork V₀ E₀ K) (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (N₃ : ImpedanceNetwork V₃ E₃ K)
    (N₄ : ImpedanceNetwork V₄ E₄ K) (i : E₀ ⊕ E₁ ⊕ E₂ ⊕ E₃ ⊕ E₄ → K) :
    (∀ w, (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (.inr (.arm0 w)) =
      N₀.edgeDiv (i ∘ Sum.inl) w.val) ∧
    (∀ w, (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (.inr (.arm1 w)) =
      N₁.edgeDiv (i ∘ Sum.inr ∘ Sum.inl) w.val) ∧
    (∀ w, (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (.inr (.arm2 w)) =
      N₂.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) w.val) ∧
    (∀ w, (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (.inr (.arm3 w)) =
      N₃.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) w.val) ∧
    (∀ w, (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).edgeDiv i (.inr (.arm4 w)) =
      N₄.edgeDiv (i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) w.val) := by
  have inj₀ : Function.Injective (@WheatstoneInt.arm0 V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K
      N₀ N₁ N₂ N₃ N₄) := fun _ _ h ↦ by cases h; rfl
  have inj₁ : Function.Injective (@WheatstoneInt.arm1 V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K
      N₀ N₁ N₂ N₃ N₄) := fun _ _ h ↦ by cases h; rfl
  have inj₂ : Function.Injective (@WheatstoneInt.arm2 V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K
      N₀ N₁ N₂ N₃ N₄) := fun _ _ h ↦ by cases h; rfl
  have inj₃ : Function.Injective (@WheatstoneInt.arm3 V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K
      N₀ N₁ N₂ N₃ N₄) := fun _ _ h ↦ by cases h; rfl
  have inj₄ : Function.Injective (@WheatstoneInt.arm4 V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ K
      N₀ N₁ N₂ N₃ N₄) := fun _ _ h ↦ by cases h; rfl
  refine ⟨fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩ <;>
    · rw [edgeDiv_def, edgeDiv_def]
      simp only [wheatstoneSubst, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp [embedTwo_eq_inr_iff, inj₀, inj₁, inj₂, inj₃, inj₄, embedTwo_eq_inr_ne]

/-- Substituting subnetworks of linear impedances `Z₀, ..., Z₄` into the five arms of a
Wheatstone bridge realizes the same two-terminal linear impedance `Z_W` as `wheatstoneBridge`. -/
theorem LinearImpedance.wheatstoneSubst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*} {K : Type w}
    [Field K] [Finite V₀] [Finite V₁] [Finite V₂] [Finite V₃] [Finite V₄]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    [Fintype E₀] [Fintype E₁] [Fintype E₂] [Fintype E₃] [Fintype E₄]
    {N₀ : ImpedanceNetwork V₀ E₀ K} {N₁ : ImpedanceNetwork V₁ E₁ K}
    {N₂ : ImpedanceNetwork V₂ E₂ K} {N₃ : ImpedanceNetwork V₃ E₃ K}
    {N₄ : ImpedanceNetwork V₄ E₄ K} {Z₀ Z₁ Z₂ Z₃ Z₄ Z_W : K}
    (h₀ : N₀.LinearImpedance Z₀) (h₁ : N₁.LinearImpedance Z₁)
    (h₂ : N₂.LinearImpedance Z₂) (h₃ : N₃.LinearImpedance Z₃)
    (h₄ : N₄.LinearImpedance Z₄)
    (hW : (wheatstoneBridge Z₀ Z₁ Z₂ Z₃ Z₄).LinearImpedance Z_W) :
    (ImpedanceNetwork.wheatstoneSubst N₀ N₁ N₂ N₃ N₄).LinearImpedance Z_W := by
  have := Fintype.ofFinite V₀; have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  have := Fintype.ofFinite V₃; have := Fintype.ofFinite V₄
  rw [linearImpedance_iff] at h₀ h₁ h₂ h₃ h₄ hW ⊢; refine ⟨?_, fun α φ i hflow ↦ ?_⟩
  · obtain ⟨φW, iW, hflowW⟩ := hW.1
    obtain ⟨φ₀, i₀, hflow₀⟩ := h₀.1; obtain ⟨φ₁, i₁, hflow₁⟩ := h₁.1
    obtain ⟨φ₂, i₂, hflow₂⟩ := h₂.1; obtain ⟨φ₃, i₃, hflow₃⟩ := h₃.1
    obtain ⟨φ₄, i₄, hflow₄⟩ := h₄.1
    obtain ⟨hohmW, hkclW⟩ := (isFlowState_iff _ _ _ _).mp hflowW
    obtain ⟨hohm₀, hkcl₀⟩ := (isFlowState_iff _ _ _ _).mp hflow₀
    obtain ⟨hohm₁, hkcl₁⟩ := (isFlowState_iff _ _ _ _).mp hflow₁
    obtain ⟨hohm₂, hkcl₂⟩ := (isFlowState_iff _ _ _ _).mp hflow₂
    obtain ⟨hohm₃, hkcl₃⟩ := (isFlowState_iff _ _ _ _).mp hflow₃
    obtain ⟨hohm₄, hkcl₄⟩ := (isFlowState_iff _ _ _ _).mp hflow₄
    let φ_int : WheatstoneInt N₀ N₁ N₂ N₃ N₄ → K
      | .arm0 w => φW 1 + iW 0 * (φ₀ w.val - φ₀ N₀.sink)
      | .arm1 w => φW 2 + iW 1 * (φ₁ w.val - φ₁ N₁.sink)
      | .arm2 w => φW 3 + iW 2 * (φ₂ w.val - φ₂ N₂.sink)
      | .arm3 w => φW 3 + iW 3 * (φ₃ w.val - φ₃ N₃.sink)
      | .arm4 w => φW 2 + iW 4 * (φ₄ w.val - φ₄ N₄.sink)
    let i : E₀ ⊕ E₁ ⊕ E₂ ⊕ E₃ ⊕ E₄ → K :=
      Sum.elim (fun e ↦ iW 0 * i₀ e) (Sum.elim (fun e ↦ iW 1 * i₁ e)
        (Sum.elim (fun e ↦ iW 2 * i₂ e) (Sum.elim (fun e ↦ iW 3 * i₃ e) (fun e ↦ iW 4 * i₄ e))))
    refine ⟨Sum.elim φW φ_int, i, (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ ?_, fun v ↦ ?_⟩⟩
    · rcases e with e | e | e | e | e
      · exact embedTwo_ohm N₀ .arm0 φW φ_int φ₀ i₀ (iW 0) (fun _ ↦ rfl)
          (by rw [show φ₀ N₀.source - φ₀ N₀.sink = Z₀ by simpa using h₀.2 1 _ _ hflow₀]
              exact (hohmW 0).symm) hohm₀ e
      · exact embedTwo_ohm N₁ .arm1 φW φ_int φ₁ i₁ (iW 1) (fun _ ↦ rfl)
          (by rw [show φ₁ N₁.source - φ₁ N₁.sink = Z₁ by simpa using h₁.2 1 _ _ hflow₁]
              exact (hohmW 1).symm) hohm₁ e
      · exact embedTwo_ohm N₂ .arm2 φW φ_int φ₂ i₂ (iW 2) (fun _ ↦ rfl)
          (by rw [show φ₂ N₂.source - φ₂ N₂.sink = Z₂ by simpa using h₂.2 1 _ _ hflow₂]
              exact (hohmW 2).symm) hohm₂ e
      · exact embedTwo_ohm N₃ .arm3 φW φ_int φ₃ i₃ (iW 3) (fun _ ↦ rfl)
          (by rw [show φ₃ N₃.source - φ₃ N₃.sink = Z₃ by simpa using h₃.2 1 _ _ hflow₃]
              exact (hohmW 3).symm) hohm₃ e
      · exact embedTwo_ohm N₄ .arm4 φW φ_int φ₄ i₄ (iW 4) (fun _ ↦ rfl)
          (by rw [show φ₄ N₄.source - φ₄ N₄.sink = Z₄ by simpa using h₄.2 1 _ _ hflow₄]
              exact (hohmW 4).symm) hohm₄ e
    · have hdiv := edgeDiv_wheatstoneSubst_inr N₀ N₁ N₂ N₃ N₄ i
      rcases v with x | (w | w | w | w | w)
      · rw [edgeDiv_wheatstoneSubst_inl]
        change (if x = 0 then N₀.edgeDiv (fun e ↦ iW 0 * i₀ e) N₀.source else 0) +
          (if x = 1 then N₀.edgeDiv (fun e ↦ iW 0 * i₀ e) N₀.sink else 0) +
          ((if x = 0 then N₁.edgeDiv (fun e ↦ iW 1 * i₁ e) N₁.source else 0) +
            (if x = 2 then N₁.edgeDiv (fun e ↦ iW 1 * i₁ e) N₁.sink else 0)) +
          ((if x = 1 then N₂.edgeDiv (fun e ↦ iW 2 * i₂ e) N₂.source else 0) +
            (if x = 3 then N₂.edgeDiv (fun e ↦ iW 2 * i₂ e) N₂.sink else 0)) +
          ((if x = 2 then N₃.edgeDiv (fun e ↦ iW 3 * i₃ e) N₃.source else 0) +
            (if x = 3 then N₃.edgeDiv (fun e ↦ iW 3 * i₃ e) N₃.sink else 0)) +
          ((if x = 1 then N₄.edgeDiv (fun e ↦ iW 4 * i₄ e) N₄.source else 0) +
            (if x = 2 then N₄.edgeDiv (iW 4 * i₄ ·) N₄.sink else 0)) = _
        rw [N₀.edgeDiv_const_mul, N₀.edgeDiv_const_mul, N₁.edgeDiv_const_mul,
          N₁.edgeDiv_const_mul, N₂.edgeDiv_const_mul, N₂.edgeDiv_const_mul,
          N₃.edgeDiv_const_mul, N₃.edgeDiv_const_mul, N₄.edgeDiv_const_mul,
          N₄.edgeDiv_const_mul, hkcl₀ N₀.source, hkcl₀ N₀.sink, hkcl₁ N₁.source,
          hkcl₁ N₁.sink, hkcl₂ N₂.source, hkcl₂ N₂.sink, hkcl₃ N₃.source,
          hkcl₃ N₃.sink, hkcl₄ N₄.source, hkcl₄ N₄.sink]
        simp only [one_mul, unitDemand_apply_left N₀.source_ne_sink,
          unitDemand_apply_right N₀.source_ne_sink, unitDemand_apply_left N₁.source_ne_sink,
          unitDemand_apply_right N₁.source_ne_sink, unitDemand_apply_left N₂.source_ne_sink,
          unitDemand_apply_right N₂.source_ne_sink, unitDemand_apply_left N₃.source_ne_sink,
          unitDemand_apply_right N₃.source_ne_sink, unitDemand_apply_left N₄.source_ne_sink,
          unitDemand_apply_right N₄.source_ne_sink, wheatstoneSubst_source, wheatstoneSubst_sink]
        have hkx := hkclW x
        simp only [edgeDiv_def, wheatstoneBridge_src, wheatstoneBridge_dst, Fin.sum_univ_five,
          wheatstoneBridge_source, wheatstoneBridge_sink, one_mul] at hkx
        fin_cases x <;> simp at hkx ⊢ <;> linear_combination hkx
      · rw [hdiv.1 w, show i ∘ Sum.inl = fun e ↦ iW 0 * i₀ e from rfl, N₀.edgeDiv_const_mul,
          hkcl₀ w.val, one_mul, unitDemand_apply_of_ne w.property.1 w.property.2]; simp
      · rw [hdiv.2.1 w, show i ∘ Sum.inr ∘ Sum.inl = fun e ↦ iW 1 * i₁ e from rfl,
          N₁.edgeDiv_const_mul, hkcl₁ w.val, one_mul, unitDemand_apply_of_ne w.property.1
              w.property.2]; simp
      · rw [hdiv.2.2.1 w, show i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = fun e ↦ iW 2 * i₂ e from rfl,
          N₂.edgeDiv_const_mul, hkcl₂ w.val, one_mul, unitDemand_apply_of_ne w.property.1
              w.property.2]; simp
      · rw [hdiv.2.2.2.1 w,
          show i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl = fun e ↦ iW 3 * i₃ e from rfl,
          N₃.edgeDiv_const_mul, hkcl₃ w.val, one_mul, unitDemand_apply_of_ne w.property.1
              w.property.2]; simp
      · rw [hdiv.2.2.2.2 w,
          show i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr = fun e ↦ iW 4 * i₄ e from rfl,
          N₄.edgeDiv_const_mul, hkcl₄ w.val, one_mul, unitDemand_apply_of_ne w.property.1
              w.property.2]; simp
  · obtain ⟨hohm, hkcl⟩ := (isFlowState_iff _ _ _ _).mp hflow
    have hdiv := edgeDiv_wheatstoneSubst_inr N₀ N₁ N₂ N₃ N₄ i
    let i₀ := i ∘ Sum.inl; let i₁ := i ∘ Sum.inr ∘ Sum.inl
    let i₂ := i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let i₃ := i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl
    let i₄ := i ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr
    have hs₀ := embedTwo_isFlowState N₀ 0 1 .arm0 φ i₀
      (fun e ↦ by dsimp [wheatstoneSubst] at *; exact hohm (.inl e))
      (fun w ↦ by have hk := hkcl (.inr (.arm0 w)); rw [hdiv.1 w] at hk; simpa using hk)
    have hs₁ := embedTwo_isFlowState N₁ 0 2 .arm1 φ i₁
      (fun e ↦ by dsimp [wheatstoneSubst] at *; exact hohm (.inr (.inl e)))
      (fun w ↦ by have hk := hkcl (.inr (.arm1 w)); rw [hdiv.2.1 w] at hk; simpa using hk)
    have hs₂ := embedTwo_isFlowState N₂ 1 3 .arm2 φ i₂
      (fun e ↦ by dsimp [wheatstoneSubst] at *; exact hohm (.inr (.inr (.inl e))))
      (fun w ↦ by have hk := hkcl (.inr (.arm2 w)); rw [hdiv.2.2.1 w] at hk; simpa using hk)
    have hs₃ := embedTwo_isFlowState N₃ 2 3 .arm3 φ i₃
      (fun e ↦ by dsimp [wheatstoneSubst] at *; exact hohm (.inr (.inr (.inr (.inl e)))))
      (fun w ↦ by have hk := hkcl (.inr (.arm3 w)); rw [hdiv.2.2.2.1 w] at hk; simpa using hk)
    have hs₄ := embedTwo_isFlowState N₄ 1 2 .arm4 φ i₄
      (fun e ↦ by dsimp [wheatstoneSubst] at *; exact hohm (.inr (.inr (.inr (.inr e)))))
      (fun w ↦ by have hk := hkcl (.inr (.arm4 w)); rw [hdiv.2.2.2.2 w] at hk; simpa using hk)
    let I : Fin 5 → K
      | 0 => N₀.edgeDiv i₀ N₀.source | 1 => N₁.edgeDiv i₁ N₁.source
      | 2 => N₂.edgeDiv i₂ N₂.source | 3 => N₃.edgeDiv i₃ N₃.source | 4 => N₄.edgeDiv i₄ N₄.source
    have hsW : (wheatstoneBridge Z₀ Z₁ Z₂ Z₃ Z₄).IsFlowState α (fun x ↦ φ (.inl x)) I := by
      rw [isFlowState_iff]; refine ⟨fun k ↦ ?_, fun x ↦ ?_⟩
      · fin_cases k
        · simpa [I, embedTwo_left, embedTwo_right] using (h₀.2 _ _ i₀ hs₀).symm
        · simpa [I, embedTwo_left, embedTwo_right] using (h₁.2 _ _ i₁ hs₁).symm
        · simpa [I, embedTwo_left, embedTwo_right] using (h₂.2 _ _ i₂ hs₂).symm
        · simpa [I, embedTwo_left, embedTwo_right] using (h₃.2 _ _ i₃ hs₃).symm
        · simpa [I, embedTwo_left, embedTwo_right] using (h₄.2 _ _ i₄ hs₄).symm
      · have hkx := hkcl (.inl x); rw [edgeDiv_wheatstoneSubst_inl] at hkx
        change ((if x = 0 then I 0 else 0) + (if x = 1 then N₀.edgeDiv i₀ N₀.sink else 0)) +
          ((if x = 0 then I 1 else 0) + (if x = 2 then N₁.edgeDiv i₁ N₁.sink else 0)) +
          ((if x = 1 then I 2 else 0) + (if x = 3 then N₂.edgeDiv i₂ N₂.sink else 0)) +
          ((if x = 2 then I 3 else 0) + (if x = 3 then N₃.edgeDiv i₃ N₃.sink else 0)) +
          ((if x = 1 then I 4 else 0) + (if x = 2 then N₄.edgeDiv i₄ N₄.sink else 0)) = _ at hkx
        rw [show N₀.edgeDiv i₀ N₀.sink = -I 0 by
              simpa [I, N₀.source_ne_sink] using ((isFlowState_iff _ _ _ _).mp hs₀).2 N₀.sink,
          show N₁.edgeDiv i₁ N₁.sink = -I 1 by
            simpa [I, N₁.source_ne_sink] using ((isFlowState_iff _ _ _ _).mp hs₁).2 N₁.sink,
          show N₂.edgeDiv i₂ N₂.sink = -I 2 by
            simpa [I, N₂.source_ne_sink] using ((isFlowState_iff _ _ _ _).mp hs₂).2 N₂.sink,
          show N₃.edgeDiv i₃ N₃.sink = -I 3 by
            simpa [I, N₃.source_ne_sink] using ((isFlowState_iff _ _ _ _).mp hs₃).2 N₃.sink,
          show N₄.edgeDiv i₄ N₄.sink = -I 4 by
            simpa [I, N₄.source_ne_sink] using ((isFlowState_iff _ _ _ _).mp hs₄).2 N₄.sink]
          at hkx
        fin_cases x <;>
          (simp [edgeDiv_def, Fin.sum_univ_five, I] at hkx ⊢; linear_combination hkx)
    simpa [wheatstoneSubst_source, wheatstoneSubst_sink] using hW.2 α (fun x ↦ φ (.inl x)) I hsW

end WheatstoneSubst

end ImpedanceNetwork

end ElectricalNetwork
