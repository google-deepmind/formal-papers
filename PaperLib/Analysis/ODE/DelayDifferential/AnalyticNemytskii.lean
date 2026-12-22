/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.DelayDifferential.WienerPeriodic
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Analytic Nemytskii Superposition in Periodic Wiener Algebras

This module develops analytic Nemytskii superposition operators on the polynomial-weighted periodic
Wiener Banach algebras `ODE.WienerPeriodic k`
(`PaperLib.Analysis.ODE.DelayDifferential.WienerPeriodic`) in
`namespace PaperLib.Analysis.ODE.DelayDifferential`:

1. **Product coordinate isometric identification**
   (`PaperLib.Analysis.ODE.DelayDifferential.prodFinAppendEquiv`): the linear isometric equivalence
   `(Fin m₁ → ℝ) × (Fin m₂ → ℝ) ≃ₗᵢ[ℝ] (Fin (m₁ + m₂) → ℝ)` via `Fin.addCases`.
2. **Multilinear Wiener lifts** (`PaperLib.Analysis.ODE.DelayDifferential.multilinearWiener`):
   lifting every continuous `d`-multilinear form on `Fin m → ℝ` to a polynomial map
   `(Fin m → ODE.WienerPeriodic k) → ODE.WienerPeriodic k`, preserving `ODE.IsRealSymm` and
   `ODE.embedWiener`, evaluating pointwise via `ODE.evalFourierReal`, and satisfying quantitative
   norm and local Lipschitz bounds.
3. **Analytic power-series lifts** (`PaperLib.Analysis.ODE.DelayDifferential.analyticSeriesWiener`,
   `PaperLib.Analysis.ODE.DelayDifferential.exists_analyticWienerLift`,
   `PaperLib.Analysis.ODE.DelayDifferential.exists_analyticWienerLift_prod`): lifting any map
   `f : (Fin m → ℝ) → (Fin n → ℝ)` (or paired map
   `N : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) → (Fin n → ℝ)`) that is real-analytic at the origin with
   vanishing value and derivative at `0` to `ODE.WienerPeriodic k` simultaneously for all `k : ℕ`,
   with real-symmetry preservation, quadratic norm estimate, local Lipschitz bound, pointwise
   Fourier evaluation, and `ODE.embedWiener` compatibility.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Analysis.ODE.DelayDifferential.prodFinAppendEquiv`: isometric `ℝ`-linear equivalence
  `(Fin m₁ → ℝ) × (Fin m₂ → ℝ) ≃ₗᵢ[ℝ] (Fin (m₁ + m₂) → ℝ)`.
* `PaperLib.Analysis.ODE.DelayDifferential.multilinearWiener`: lift of a continuous multilinear
  form to `ODE.WienerPeriodic k`.
* `PaperLib.Analysis.ODE.DelayDifferential.analyticSeriesWiener`: coordinatewise formal power-series
  lift on `Fin m → ODE.WienerPeriodic k`.

## Main results

* `PaperLib.Analysis.ODE.DelayDifferential.isRealSymm_multilinearWiener`,
  `PaperLib.Analysis.ODE.DelayDifferential.embedWiener_multilinearWiener`,
  `PaperLib.Analysis.ODE.DelayDifferential.norm_multilinearWiener_le`,
  `PaperLib.Analysis.ODE.DelayDifferential.norm_multilinearWiener_sub_le`,
  `PaperLib.Analysis.ODE.DelayDifferential.evalFourierReal_multilinearWiener`: structural, norm,
  Lipschitz, and evaluation identities for multilinear Wiener lifts.
* `PaperLib.Analysis.ODE.DelayDifferential.exists_analyticWienerLift`,
  `PaperLib.Analysis.ODE.DelayDifferential.exists_analyticWienerLift_prod`: analytic Nemytskii
  lift theorems on closed balls of `Fin m → ODE.WienerPeriodic k` and
  `(Fin m₁ → ODE.WienerPeriodic k) × (Fin m₂ → ODE.WienerPeriodic k)`.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators* (1990), Cambridge University
  Press, doi:10.1017/cbo9780511897450.
* J. K. Hale and S. M. Verduyn Lunel, *Introduction to Functional Differential Equations* (1993),
  Springer, doi:10.1007/978-1-4612-4342-7.
* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).

## Tags

Wiener algebra, Nemytskii operator, superposition operator, analytic function, periodic solution
-/

public section

open Filter ODE Set Topology
open scoped NNReal ENNReal

namespace PaperLib.Analysis.ODE.DelayDifferential

section LinearAlgebraicEquiv

private theorem fin_addCases_sub {m₁ m₂ : ℕ} {α : Type*} [Sub α]
    (u₁ u₂ : Fin m₁ → α) (v₁ v₂ : Fin m₂ → α) :
    (Fin.addCases (u₁ - u₂) (v₁ - v₂) : Fin (m₁ + m₂) → α) =
      (Fin.addCases u₁ v₁ : Fin (m₁ + m₂) → α) - Fin.addCases u₂ v₂ := by
  ext k
  cases k using Fin.addCases <;> simp

private theorem norm_fin_addCases {m₁ m₂ : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    (u : Fin m₁ → α) (v : Fin m₂ → α) :
    ‖(Fin.addCases u v : Fin (m₁ + m₂) → α)‖ = ‖(u, v)‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (u, v))]
    intro k
    cases k using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left]
      exact (norm_le_pi_norm u i).trans (le_max_left _ _)
    | right i =>
      rw [Fin.addCases_right]
      exact (norm_le_pi_norm v i).trans (le_max_right _ _)
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      dsimp only
      rw [← Fin.addCases_left (m := m₁) (n := m₂) (motive := fun _ ↦ α) (left := u) (right := v) i]
      exact norm_le_pi_norm (Fin.addCases u v : Fin (m₁ + m₂) → α) (Fin.castAdd m₂ i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      dsimp only
      rw [← Fin.addCases_right (m := m₁) (n := m₂) (motive := fun _ ↦ α) (left := u) (right := v) i]
      exact norm_le_pi_norm (Fin.addCases u v : Fin (m₁ + m₂) → α) (Fin.natAdd m₁ i)

private theorem isRealSymm_fin_addCases {m₁ m₂ k : ℕ} {u : Fin m₁ → WienerPeriodic k}
    {v : Fin m₂ → WienerPeriodic k} (hu : ∀ i, IsRealSymm (u i)) (hv : ∀ i, IsRealSymm (v i)) :
    ∀ j : Fin (m₁ + m₂), IsRealSymm ((Fin.addCases u v : Fin (m₁ + m₂) → WienerPeriodic k) j) :=
  fun j ↦ by
  cases j using Fin.addCases with
  | left i => simpa using hu i
  | right i => simpa using hv i

/-- Isometric `ℝ`-linear equivalence `(Fin m₁ → ℝ) × (Fin m₂ → ℝ) ≃ₗᵢ[ℝ] (Fin (m₁ + m₂) → ℝ)`. -/
@[expose]
noncomputable def prodFinAppendEquiv (m₁ m₂ : ℕ) :
    (Fin m₁ → ℝ) × (Fin m₂ → ℝ) ≃ₗᵢ[ℝ] (Fin (m₁ + m₂) → ℝ) where
  toFun p := Fin.addCases p.1 p.2
  invFun w := (fun i ↦ w (Fin.castAdd m₂ i), fun i ↦ w (Fin.natAdd m₁ i))
  map_add' p q := by
    ext k
    cases k using Fin.addCases <;> simp
  map_smul' r p := by
    ext k
    cases k using Fin.addCases <;> simp
  left_inv p := by ext i <;> simp
  right_inv w := by
    ext k
    cases k using Fin.addCases <;> simp
  norm_map' p := by
    change ‖(Fin.addCases p.1 p.2 : Fin (m₁ + m₂) → ℝ)‖ = ‖p‖
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg p)]
      intro k
      cases k using Fin.addCases with
      | left i =>
        rw [Fin.addCases_left]
        exact (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
      | right i =>
        rw [Fin.addCases_right]
        exact (norm_le_pi_norm p.2 i).trans (le_max_right _ _)
    · rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        rw [← Fin.addCases_left (m := m₁) (n := m₂) (motive := fun _ ↦ ℝ)
          (left := p.1) (right := p.2) i]
        exact norm_le_pi_norm (Fin.addCases p.1 p.2 : Fin (m₁ + m₂) → ℝ) (Fin.castAdd m₂ i)
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        rw [← Fin.addCases_right (m := m₁) (n := m₂) (motive := fun _ ↦ ℝ)
          (left := p.1) (right := p.2) i]
        exact norm_le_pi_norm (Fin.addCases p.1 p.2 : Fin (m₁ + m₂) → ℝ) (Fin.natAdd m₁ i)

/-- Forward evaluation of `prodFinAppendEquiv`. -/
@[simp, grind =] theorem prodFinAppendEquiv_apply (m₁ m₂ : ℕ)
    (p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :
    prodFinAppendEquiv m₁ m₂ p = Fin.addCases p.1 p.2 := (rfl)

/-- Inverse evaluation of `prodFinAppendEquiv`. -/
@[simp, grind =] theorem prodFinAppendEquiv_symm_apply (m₁ m₂ : ℕ)
    (w : Fin (m₁ + m₂) → ℝ) :
    (prodFinAppendEquiv m₁ m₂).symm w =
      (fun i ↦ w (Fin.castAdd m₂ i), fun i ↦ w (Fin.natAdd m₁ i)) := (rfl)

end LinearAlgebraicEquiv

section MultilinearLift

/-- Lift a continuous `d`-multilinear form
`M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ Fin m → ℝ) ℝ`
to a polynomial map `(Fin m → WienerPeriodic k) → WienerPeriodic k` by expanding in the
standard coordinate basis of `Fin m → ℝ`. -/
@[expose]
noncomputable def multilinearWiener {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    (u : Fin m → WienerPeriodic k) : WienerPeriodic k :=
  ∑ α : Fin d → Fin m,
    ((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, u (α j)

/-- Definitional equation for `multilinearWiener`. -/
theorem multilinearWiener_def {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    (u : Fin m → WienerPeriodic k) :
    multilinearWiener M u =
      ∑ α : Fin d → Fin m,
        ((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, u (α j) := (rfl)

private theorem isRealSymm_finsetProd {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WienerPeriodic k) (hf : ∀ i ∈ s, IsRealSymm (f i)) :
    IsRealSymm (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealSymm_one (k := k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem embedWiener_finsetProd {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WienerPeriodic (k + 1)) :
    embedWiener k (∏ i ∈ s, f i) = ∏ i ∈ s, embedWiener k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, embedWiener_mul, ih]

private theorem isRealSymm_finsetSum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WienerPeriodic k) (hf : ∀ i ∈ s, IsRealSymm (f i)) :
    IsRealSymm (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `multilinearWiener` preserves `ODE.IsRealSymm`. -/
theorem isRealSymm_multilinearWiener {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    {u : Fin m → WienerPeriodic k} (hu : ∀ j, IsRealSymm (u j)) :
    IsRealSymm (multilinearWiener M u) := by
  rw [multilinearWiener_def]
  refine isRealSymm_finsetSum Finset.univ _ fun α _ ↦ ?_
  exact (isRealSymm_finsetProd Finset.univ _ fun j _ ↦ hu (α j)).smul_real _

/-- `ODE.embedWiener` commutes with `multilinearWiener`. -/
theorem embedWiener_multilinearWiener {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    (u : Fin m → WienerPeriodic (k + 1)) :
    embedWiener k (multilinearWiener M u) =
      multilinearWiener M (fun j ↦ embedWiener k (u j)) := by
  simp only [multilinearWiener_def, map_sum, map_smul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [embedWiener_finsetProd Finset.univ (fun j ↦ u (α j))]

private theorem norm_basis_apply_le {m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ) (α : Fin d → Fin m) :
    ‖M (fun j ↦ Pi.single (α j) (1 : ℝ))‖ ≤ ‖M‖ := by
  refine (M.le_opNorm _).trans ?_
  have hprod : (∏ j : Fin d, ‖(Pi.single (α j) (1 : ℝ) : Fin m → ℝ)‖) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Pi.norm_single, norm_one]
  rw [hprod, mul_one]

/-- Norm bound for `multilinearWiener`:
`‖multilinearWiener M u‖ ≤ (m : ℝ) ^ d * ‖M‖ * ‖u‖ ^ d`. -/
theorem norm_multilinearWiener_le {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    (u : Fin m → WienerPeriodic k) :
    ‖multilinearWiener M u‖ ≤ (m : ℝ) ^ d * ‖M‖ * ‖u‖ ^ d := by
  rw [multilinearWiener_def]
  calc ‖∑ α : Fin d → Fin m,
          ((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, u (α j)‖
      ≤ ∑ α : Fin d → Fin m,
          ‖((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, u (α j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _α : Fin d → Fin m, ‖M‖ * ‖u‖ ^ d := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [norm_smul, Complex.norm_real]
        have hprod : ‖∏ j : Fin d, u (α j)‖ ≤ ‖u‖ ^ d := by
          refine (Finset.norm_prod_le Finset.univ fun j ↦ u (α j)).trans ?_
          calc ∏ j : Fin d, ‖u (α j)‖
              ≤ ∏ _j : Fin d, ‖u‖ := by
                gcongr with j
                exact norm_le_pi_norm u (α j)
            _ = ‖u‖ ^ d := by simp
        exact mul_le_mul (norm_basis_apply_le M α) hprod (norm_nonneg _) (norm_nonneg M)
    _ = (m : ℝ) ^ d * ‖M‖ * ‖u‖ ^ d := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]

private theorem norm_fin_prod_sub_le_max {A : Type*} [NormedCommRing A] [NormOneClass A] :
    ∀ {d : ℕ} (a b : Fin d → A) {ρ δ : ℝ}, 0 ≤ ρ → 0 ≤ δ →
      (∀ j, ‖a j‖ ≤ ρ) → (∀ j, ‖b j‖ ≤ ρ) → (∀ j, ‖a j - b j‖ ≤ δ) →
      ‖∏ j : Fin d, a j - ∏ j : Fin d, b j‖ ≤ (d : ℝ) * ρ ^ (d - 1) * δ
  | 0, a, b, ρ, δ, _, _, _, _, _ => by simp
  | d + 1, a, b, ρ, δ, hρ, hδ, ha, hb, hab => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hid : a 0 * (∏ i : Fin d, a i.succ) - b 0 * (∏ i : Fin d, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin d, a i.succ) +
          b 0 * ((∏ i : Fin d, a i.succ) - (∏ i : Fin d, b i.succ)) := by
      ring
    rw [hid]
    have hprod_a : ‖∏ i : Fin d, a i.succ‖ ≤ ρ ^ d := by
      refine (Finset.norm_prod_le Finset.univ fun i : Fin d ↦ a i.succ).trans ?_
      calc ∏ i : Fin d, ‖a i.succ‖
          ≤ ∏ _i : Fin d, ρ := by
            gcongr with j
            exact ha j.succ
        _ = ρ ^ d := by simp
    have h1 : ‖(a 0 - b 0) * ∏ i : Fin d, a i.succ‖ ≤ ρ ^ d * δ := by
      calc ‖(a 0 - b 0) * ∏ i : Fin d, a i.succ‖
          ≤ ‖a 0 - b 0‖ * ‖∏ i : Fin d, a i.succ‖ := _root_.norm_mul_le _ _
        _ ≤ δ * ρ ^ d := mul_le_mul (hab 0) hprod_a (norm_nonneg _) hδ
        _ = ρ ^ d * δ := mul_comm _ _
    have h2 : ‖b 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ)‖ ≤
        (d : ℝ) * ρ ^ d * δ := by
      have ih := norm_fin_prod_sub_le_max (fun i : Fin d ↦ a i.succ) (fun i : Fin d ↦ b i.succ)
        hρ hδ (fun i ↦ ha i.succ) (fun i ↦ hb i.succ) (fun i ↦ hab i.succ)
      calc ‖b 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ)‖
          ≤ ‖b 0‖ * ‖∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ‖ := _root_.norm_mul_le _ _
        _ ≤ ρ * ((d : ℝ) * ρ ^ (d - 1) * δ) := mul_le_mul (hb 0) ih (norm_nonneg _) hρ
        _ = (d : ℝ) * ρ ^ d * δ := by
            cases d with
            | zero => simp
            | succ d' =>
              have hpow : ρ * ρ ^ ((d' + 1) - 1) = ρ ^ (d' + 1) := by
                rw [Nat.add_sub_cancel, pow_succ']
              calc ρ * (((d' + 1 : ℕ) : ℝ) * ρ ^ (d' + 1 - 1) * δ)
                  = ((d' + 1 : ℕ) : ℝ) * (ρ * ρ ^ (d' + 1 - 1)) * δ := by ring
                _ = ((d' + 1 : ℕ) : ℝ) * ρ ^ (d' + 1) * δ := by rw [hpow]
    calc ‖(a 0 - b 0) * ∏ i : Fin d, a i.succ +
            b 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ)‖
        ≤ ‖(a 0 - b 0) * ∏ i : Fin d, a i.succ‖ +
            ‖b 0 * (∏ i : Fin d, a i.succ - ∏ i : Fin d, b i.succ)‖ := norm_add_le _ _
      _ ≤ ρ ^ d * δ + (d : ℝ) * ρ ^ d * δ := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℝ) * ρ ^ ((d + 1) - 1) * δ := by
          rw [Nat.add_sub_cancel]; push_cast; ring

/-- Local Lipschitz estimate for `multilinearWiener`:
if `‖u‖ ≤ ρ` and `‖v‖ ≤ ρ`, then
`‖multilinearWiener M u - multilinearWiener M v‖ ≤ d * m ^ d * ‖M‖ * ρ ^ (d - 1) * ‖u - v‖`. -/
theorem norm_multilinearWiener_sub_le {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    {u v : Fin m → WienerPeriodic k} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    ‖multilinearWiener M u - multilinearWiener M v‖ ≤
      (d : ℝ) * (m : ℝ) ^ d * ‖M‖ * ρ ^ (d - 1) * ‖u - v‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg u).trans hu
  rw [multilinearWiener_def, multilinearWiener_def, ← Finset.sum_sub_distrib]
  calc ‖∑ α : Fin d → Fin m,
          (((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, u (α j) -
            ((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) • ∏ j : Fin d, v (α j))‖
      ≤ ∑ α : Fin d → Fin m,
          ‖((M (fun j ↦ Pi.single (α j) (1 : ℝ)) : ℝ) : ℂ) •
            (∏ j : Fin d, u (α j) - ∏ j : Fin d, v (α j))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
        rw [smul_sub]
    _ ≤ ∑ _α : Fin d → Fin m, ‖M‖ * ((d : ℝ) * ρ ^ (d - 1) * ‖u - v‖) := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [norm_smul, Complex.norm_real]
        have hdiff := norm_fin_prod_sub_le_max
          (fun j : Fin d ↦ u (α j)) (fun j : Fin d ↦ v (α j)) hρ (norm_nonneg (u - v))
          (fun j ↦ (norm_le_pi_norm u (α j)).trans hu)
          (fun j ↦ (norm_le_pi_norm v (α j)).trans hv)
          (fun j ↦ by
            simpa only [Pi.sub_apply] using norm_le_pi_norm (u - v) (α j))
        exact mul_le_mul (norm_basis_apply_le M α) hdiff (norm_nonneg _) (norm_nonneg M)
    _ = (d : ℝ) * (m : ℝ) ^ d * ‖M‖ * ρ ^ (d - 1) * ‖u - v‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private theorem evalFourierReal_finsetProd {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WienerPeriodic k) (hf : ∀ i ∈ s, IsRealSymm (f i)) (s₀ : ℝ) :
    evalFourierReal (∏ i ∈ s, f i) s₀ = ∏ i ∈ s, evalFourierReal (f i) s₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      evalFourierReal_mul (hf a (Finset.mem_insert_self a s))
        (isRealSymm_finsetProd s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) s₀,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem evalFourierReal_finsetSum {k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WienerPeriodic k) (s₀ : ℝ) :
    evalFourierReal (∑ i ∈ s, f i) s₀ = ∑ i ∈ s, evalFourierReal (f i) s₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalFourierReal_add, ih]

/-- Pointwise evaluation identity: on real-symmetric elements `u : Fin m → WienerPeriodic k`,
`evalFourierReal (multilinearWiener M u) s = M (fun _ ↦ fun j ↦ evalFourierReal (u j) s)`. -/
theorem evalFourierReal_multilinearWiener {k m d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) ℝ)
    {u : Fin m → WienerPeriodic k} (hu : ∀ j, IsRealSymm (u j)) (s : ℝ) :
    evalFourierReal (multilinearWiener M u) s =
      M (fun _ ↦ fun j ↦ evalFourierReal (u j) s) := by
  let x : Fin m → ℝ := fun j ↦ evalFourierReal (u j) s
  have hx_sum : x = ∑ j : Fin m, x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hM_expand :
      M (fun _ ↦ x) =
        ∑ α : Fin d → Fin m,
          (∏ j : Fin d, x (α j)) * M (fun j ↦ Pi.single (α j) (1 : ℝ)) := by
    conv_lhs => rw [hx_sum]
    change M.toMultilinearMap (fun _ ↦ ∑ j : Fin m, x j • Pi.single j (1 : ℝ)) = _
    rw [M.toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change M.toMultilinearMap (fun j ↦ x (α j) • Pi.single (α j) (1 : ℝ)) = _
    rw [M.toMultilinearMap.map_smul_univ]
    rfl
  rw [multilinearWiener_def, evalFourierReal_finsetSum, hM_expand]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [evalFourierReal_smul_real, evalFourierReal_finsetProd Finset.univ _ (fun j _ ↦ hu (α j)) s,
    mul_comm]

end MultilinearLift

section PowerSeriesLift

/-- Lift a formal power series `p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ)`
coordinatewise to `Fin m → WienerPeriodic k`. -/
@[expose]
noncomputable def analyticSeriesWiener {k m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    (u : Fin m → WienerPeriodic k) (i : Fin n) : WienerPeriodic k :=
  ∑' d : ℕ, multilinearWiener
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).compContinuousMultilinearMap
      (p d)) u

/-- Definitional equation for `analyticSeriesWiener`. -/
theorem analyticSeriesWiener_def {k m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    (u : Fin m → WienerPeriodic k) (i : Fin n) :
    analyticSeriesWiener p u i =
      ∑' d : ℕ, multilinearWiener
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          i).compContinuousMultilinearMap (p d)) u := (rfl)

private lemma norm_proj_compMultilinear_le {m n d : ℕ} (i : Fin n)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ (Fin m → ℝ)) (Fin n → ℝ)) :
    ‖(ContinuousLinearMap.proj (R := ℝ) i).compContinuousMultilinearMap M‖ ≤ ‖M‖ := by
  let P : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  refine (P.norm_compContinuousMultilinearMap_le M).trans ?_
  have hproj : ‖P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact norm_le_pi_norm x i
  calc ‖P‖ * ‖M‖ ≤ 1 * ‖M‖ := mul_le_mul_of_nonneg_right hproj (norm_nonneg M)
    _ = ‖M‖ := one_mul _

private lemma term_bound_of_lt_radius {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbd : ∀ d : ℕ, ‖p d‖ * (r₀ : ℝ) ^ d ≤ C₀)
    (ρ₀ : ℝ) (hρ₀_eq : (m : ℝ) * ρ₀ ≤ (1 / 2 : ℝ) * (r₀ : ℝ)) (hρ₀_pos : 0 < ρ₀)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ ρ₀) :
    ∀ k : ℕ,
      (m : ℝ) ^ (k + 2) * ‖p (k + 2)‖ * ρ ^ (k + 2) ≤
        (C₀ / (2 * ρ₀ ^ 2)) * (1 / 2 : ℝ) ^ k * ρ ^ 2 ∧
      ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (k + 2) * ‖p (k + 2)‖ * ρ ^ (k + 1) ≤
        (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * ((k + 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ρ := by
  intro k
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := hr₀
  have hmr_le : (m : ℝ) * ρ ≤ (r₀ : ℝ) / 2 := by
    calc (m : ℝ) * ρ ≤ (m : ℝ) * ρ₀ := mul_le_mul_of_nonneg_left hρ_le (Nat.cast_nonneg m)
      _ ≤ (1 / 2 : ℝ) * (r₀ : ℝ) := hρ₀_eq
      _ = (r₀ : ℝ) / 2 := by ring
  by_cases hm0 : m = 0
  · subst hm0
    simp only [CharP.cast_eq_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, mul_zero]
    constructor <;> positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hratio : (m : ℝ) * ρ₀ ≤ (r₀ : ℝ) / 2 := by linarith
    have hmρ_div : (m : ℝ) * ρ / (r₀ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hr₀_pos]
      linarith
    have hmρ_nn : 0 ≤ (m : ℝ) * ρ / (r₀ : ℝ) := div_nonneg (mul_nonneg hm_pos.le hρ_nn) hr₀_pos.le
    have hpowk : ((m : ℝ) * ρ / (r₀ : ℝ)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ hmρ_nn hmρ_div k
    have hp_k2 : ‖p (k + 2)‖ ≤ C₀ / (r₀ : ℝ) ^ (k + 2) :=
      (le_div_iff₀ (pow_pos hr₀_pos _)).mpr (hbd (k + 2))
    have h1_ratio : (m : ℝ) / (r₀ : ℝ) ≤ 1 / (2 * ρ₀) := by
      rw [div_le_div_iff₀ hr₀_pos (by positivity)]
      linarith
    constructor
    · calc (m : ℝ) ^ (k + 2) * ‖p (k + 2)‖ * ρ ^ (k + 2)
          ≤ (m : ℝ) ^ (k + 2) * (C₀ / (r₀ : ℝ) ^ (k + 2)) * ρ ^ (k + 2) := by gcongr
        _ = C₀ * (((m : ℝ) * ρ / (r₀ : ℝ)) ^ 2) * ((m : ℝ) * ρ / (r₀ : ℝ)) ^ k := by
            rw [mul_assoc C₀, ← pow_add, add_comm 2 k, div_pow, mul_pow]
            field_simp [hr₀_pos.ne']
        _ ≤ C₀ * (((m : ℝ) * ρ / (r₀ : ℝ)) ^ 2) * (1 / 2 : ℝ) ^ k := by
            gcongr
        _ ≤ C₀ * (((1 / (2 * ρ₀)) * ρ) ^ 2) * (1 / 2 : ℝ) ^ k := by
            gcongr
            calc (m : ℝ) * ρ / (r₀ : ℝ) = ((m : ℝ) / (r₀ : ℝ)) * ρ := by ring
              _ ≤ (1 / (2 * ρ₀)) * ρ := mul_le_mul_of_nonneg_right h1_ratio hρ_nn
        _ ≤ (C₀ / (2 * ρ₀ ^ 2)) * (1 / 2 : ℝ) ^ k * ρ ^ 2 := by
            have hhalf : C₀ * (1 / (2 * ρ₀) * ρ) ^ 2 * (1 / 2 : ℝ) ^ k =
                (C₀ / (4 * ρ₀ ^ 2)) * (1 / 2 : ℝ) ^ k * ρ ^ 2 := by
              field_simp [hρ₀_pos.ne']; ring
            rw [hhalf]
            have hle24 : C₀ / (4 * ρ₀ ^ 2) ≤ C₀ / (2 * ρ₀ ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_nonneg ρ₀, hC₀]
            gcongr
    · calc ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (k + 2) * ‖p (k + 2)‖ * ρ ^ (k + 1)
          ≤ ((k + 2 : ℕ) : ℝ) * (m : ℝ) ^ (k + 2) * (C₀ / (r₀ : ℝ) ^ (k + 2)) * ρ ^ (k + 1) := by
            gcongr
        _ = (C₀ * (m : ℝ) / (r₀ : ℝ)) * ((k + 2 : ℝ) * (((m : ℝ) * ρ / (r₀ : ℝ)) ^ k)) *
              ((m : ℝ) * ρ / (r₀ : ℝ)) := by
            have hpow_r : (r₀ : ℝ) ^ (k + 2) = (r₀ : ℝ) ^ k * (r₀ : ℝ) * (r₀ : ℝ) := by ring
            have hpow_m : (m : ℝ) ^ (k + 2) = (m : ℝ) ^ k * (m : ℝ) * (m : ℝ) := by ring
            have hpow_ρ : ρ ^ (k + 1) = ρ ^ k * ρ := by ring
            rw [hpow_r, hpow_m, hpow_ρ, div_pow, mul_pow]
            push_cast
            field_simp [hr₀_pos.ne']
        _ ≤ (C₀ * (m : ℝ) / (r₀ : ℝ)) * ((k + 2 : ℝ) * (1 / 2 : ℝ) ^ k) *
              ((1 / (2 * ρ₀)) * ρ) := by
            gcongr
            calc (m : ℝ) * ρ / (r₀ : ℝ) = ((m : ℝ) / (r₀ : ℝ)) * ρ := by ring
              _ ≤ (1 / (2 * ρ₀)) * ρ := mul_le_mul_of_nonneg_right h1_ratio hρ_nn
        _ = (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * ((k + 2 : ℝ) * (1 / 2 : ℝ) ^ k) * ρ := by
            field_simp [hr₀_pos.ne', hρ₀_pos.ne']

private noncomputable def projMultilinear {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ)) (i : Fin n) (d' : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin d' ↦ (Fin m → ℝ)) ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).compContinuousMultilinearMap
    (p d')

private lemma lift_summable_norm {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbd : ∀ d : ℕ, ‖p d‖ * (r₀ : ℝ) ^ d ≤ C₀)
    (ρ₀ : ℝ) (hρ₀_eq : (m : ℝ) * ρ₀ ≤ (1 / 2 : ℝ) * (r₀ : ℝ)) (hρ₀_pos : 0 < ρ₀)
    (hgeom_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)) :
    ∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ u : Fin m → WienerPeriodic k, ‖u‖ ≤ ρ → ∀ i : Fin n,
      Summable (fun d : ℕ ↦ ‖multilinearWiener (projMultilinear p i d) u‖) := by
  intro k ρ hρ_nn hρ_le u hu i
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((hgeom_sum.mul_left (C₀ / (2 * ρ₀ ^ 2))).mul_right (ρ ^ 2))
  have hnb := norm_multilinearWiener_le (projMultilinear p i (j + 2)) u
  have hproj : ‖projMultilinear p i (j + 2)‖ ≤ ‖p (j + 2)‖ :=
    norm_proj_compMultilinear_le i (p (j + 2))
  have htb := (term_bound_of_lt_radius p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos hρ_nn hρ_le j).1
  have hpow_u : ‖u‖ ^ (j + 2) ≤ ρ ^ (j + 2) := pow_le_pow_left₀ (norm_nonneg u) hu (j + 2)
  have hm_nn : 0 ≤ (m : ℝ) ^ (j + 2) := by positivity
  have hmul_le : (m : ℝ) ^ (j + 2) * ‖projMultilinear p i (j + 2)‖ * ‖u‖ ^ (j + 2) ≤
      (m : ℝ) ^ (j + 2) * ‖p (j + 2)‖ * ρ ^ (j + 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hproj hm_nn) hpow_u (pow_nonneg (norm_nonneg _) _)
      (mul_nonneg hm_nn (norm_nonneg _))
  exact hnb.trans (hmul_le.trans htb)

private lemma lift_term_zero {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ)) (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (k : ℕ) (u : Fin m → WienerPeriodic k) (i : Fin n) :
    multilinearWiener (projMultilinear p i 0) u = 0 ∧
      multilinearWiener (projMultilinear p i 1) u = 0 := by
  constructor <;>
  · rw [multilinearWiener_def]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp [projMultilinear, hp0, hp1]

private lemma lift_quad_bound {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbd : ∀ d : ℕ, ‖p d‖ * (r₀ : ℝ) ^ d ≤ C₀)
    (ρ₀ : ℝ) (hρ₀_eq : (m : ℝ) * ρ₀ ≤ (1 / 2 : ℝ) * (r₀ : ℝ)) (hρ₀_pos : 0 < ρ₀)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hgeom_hasSum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2)
    (C_N : ℝ) (hCq_le_CN : (C₀ / (2 * ρ₀ ^ 2)) * 2 ≤ C_N) :
    ∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : Fin m → WienerPeriodic k,
      ‖u‖ ≤ ρ → ‖analyticSeriesWiener p u‖ ≤ C_N * ρ ^ 2 := by
  intro k ρ hρ_nn hρ_le u hu_norm
  have hCN_nn : 0 ≤ C_N := (by positivity : 0 ≤ C₀ / (2 * ρ₀ ^ 2) * 2).trans hCq_le_CN
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [analyticSeriesWiener_def]
  change ‖∑' d : ℕ, multilinearWiener (projMultilinear p i d) u‖ ≤ C_N * ρ ^ 2
  have hs := lift_summable_norm p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos
    hgeom_hasSum.summable k hρ_nn hρ_le u hu_norm i
  have hsum_maj : HasSum (fun j : ℕ ↦ C₀ / (2 * ρ₀ ^ 2) * (1 / 2 : ℝ) ^ j * ρ ^ 2)
      ((C₀ / (2 * ρ₀ ^ 2) * 2) * ρ ^ 2) :=
    (hgeom_hasSum.mul_left (C₀ / (2 * ρ₀ ^ 2))).mul_right (ρ ^ 2)
  have hnorm_le := norm_tsum_le_tsum_norm hs
  have htz := lift_term_zero p hp0 hp1 k u i
  have htail : ∑' d : ℕ, ‖multilinearWiener (projMultilinear p i d) u‖ =
      ∑' j : ℕ, ‖multilinearWiener (projMultilinear p i (j + 2)) u‖ := by
    rw [← hs.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, htz.1, htz.2, norm_zero,
      add_zero]
  have hmaj : ∑' j : ℕ, ‖multilinearWiener (projMultilinear p i (j + 2)) u‖ ≤
      (C₀ / (2 * ρ₀ ^ 2) * 2) * ρ ^ 2 := by
    have hs_tail : Summable fun j : ℕ ↦ ‖multilinearWiener (projMultilinear p i (j + 2)) u‖ :=
      (summable_nat_add_iff 2).mpr hs
    refine (hs_tail.tsum_le_tsum (fun j ↦ ?_) hsum_maj.summable).trans_eq hsum_maj.tsum_eq
    have hnb := norm_multilinearWiener_le (projMultilinear p i (j + 2)) u
    have hproj := norm_proj_compMultilinear_le i (p (j + 2))
    have htb := (term_bound_of_lt_radius p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos hρ_nn hρ_le j).1
    have hpow_u : ‖u‖ ^ (j + 2) ≤ ρ ^ (j + 2) := pow_le_pow_left₀ (norm_nonneg u) hu_norm (j + 2)
    have hm_nn : 0 ≤ (m : ℝ) ^ (j + 2) := by positivity
    have hmul_le : (m : ℝ) ^ (j + 2) * ‖projMultilinear p i (j + 2)‖ * ‖u‖ ^ (j + 2) ≤
        (m : ℝ) ^ (j + 2) * ‖p (j + 2)‖ * ρ ^ (j + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hproj hm_nn) hpow_u (pow_nonneg (norm_nonneg _) _)
        (mul_nonneg hm_nn (norm_nonneg _))
    exact hnb.trans (hmul_le.trans htb)
  rw [htail] at hnorm_le
  exact (hnorm_le.trans hmaj).trans (mul_le_mul_of_nonneg_right hCq_le_CN (sq_nonneg ρ))

private lemma lift_lip_bound {m n : ℕ}
    (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ))
    {r₀ : ℝ≥0} (hr₀ : 0 < r₀) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbd : ∀ d : ℕ, ‖p d‖ * (r₀ : ℝ) ^ d ≤ C₀)
    (ρ₀ : ℝ) (hρ₀_eq : (m : ℝ) * ρ₀ ≤ (1 / 2 : ℝ) * (r₀ : ℝ)) (hρ₀_pos : 0 < ρ₀)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (hgeom_sum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k))
    (hmul_geom_hasSum : HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) 6)
    (C_N : ℝ) (hCl_le_CN : (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * 6 ≤ C_N) :
    ∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u v : Fin m → WienerPeriodic k,
      ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      ‖analyticSeriesWiener p u - analyticSeriesWiener p v‖ ≤ C_N * ρ * ‖u - v‖ := by
  intro k ρ hρ_nn hρ_le u v hu hv
  have hCN_nn : 0 ≤ C_N :=
    (by positivity : 0 ≤ C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀) * 6).trans hCl_le_CN
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [Pi.sub_apply, analyticSeriesWiener_def]
  change ‖(∑' d : ℕ, multilinearWiener (projMultilinear p i d) u) -
      (∑' d : ℕ, multilinearWiener (projMultilinear p i d) v)‖ ≤ C_N * ρ * ‖u - v‖
  have hsu := (lift_summable_norm p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos
    hgeom_sum k hρ_nn hρ_le u hu i).of_norm
  have hsv := (lift_summable_norm p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos
    hgeom_sum k hρ_nn hρ_le v hv i).of_norm
  rw [← hsu.tsum_sub hsv]
  have hs_diff : Summable (fun d : ℕ ↦ ‖multilinearWiener (projMultilinear p i d) u -
      multilinearWiener (projMultilinear p i d) v‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
      ((lift_summable_norm p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos hgeom_sum k hρ_nn hρ_le u hu i).add
        (lift_summable_norm p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos hgeom_sum k hρ_nn hρ_le v hv i))
  have hsum_maj : HasSum (fun j : ℕ ↦
      (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) * ρ)
      ((C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀) * 6) * ρ) :=
    (hmul_geom_hasSum.mul_left (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀))).mul_right ρ
  have htzu := lift_term_zero p hp0 hp1 k u i
  have htzv := lift_term_zero p hp0 hp1 k v i
  have htail : ∑' d : ℕ, ‖multilinearWiener (projMultilinear p i d) u -
        multilinearWiener (projMultilinear p i d) v‖ =
      ∑' j : ℕ, ‖multilinearWiener (projMultilinear p i (j + 2)) u -
        multilinearWiener (projMultilinear p i (j + 2)) v‖ := by
    rw [← hs_diff.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, htzu.1, htzu.2, htzv.1,
      htzv.2, sub_zero, norm_zero, add_zero]
  have hmaj : ∑' j : ℕ, ‖multilinearWiener (projMultilinear p i (j + 2)) u -
        multilinearWiener (projMultilinear p i (j + 2)) v‖ ≤
      (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀) * 6) * ρ * ‖u - v‖ := by
    have hsum_maj' := hsum_maj.mul_right ‖u - v‖
    have hs_diff_tail : Summable fun j : ℕ ↦ ‖multilinearWiener (projMultilinear p i (j + 2)) u -
        multilinearWiener (projMultilinear p i (j + 2)) v‖ :=
      (summable_nat_add_iff 2).mpr hs_diff
    refine (hs_diff_tail.tsum_le_tsum (fun j ↦ ?_) hsum_maj'.summable).trans_eq hsum_maj'.tsum_eq
    have hdiff := norm_multilinearWiener_sub_le (projMultilinear p i (j + 2)) hu hv
    have hproj := norm_proj_compMultilinear_le i (p (j + 2))
    have htb := (term_bound_of_lt_radius p hr₀ hC₀ hbd ρ₀ hρ₀_eq hρ₀_pos hρ_nn hρ_le j).2
    have hpre : ((j + 2 : ℕ) : ℝ) * (m : ℝ) ^ (j + 2) * ‖projMultilinear p i (j + 2)‖ *
        ρ ^ ((j + 2) - 1) * ‖u - v‖ ≤
        ((j + 2 : ℕ) : ℝ) * (m : ℝ) ^ (j + 2) * ‖p (j + 2)‖ * ρ ^ (j + 1) * ‖u - v‖ := by
      rw [show j + 2 - 1 = j + 1 by omega]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ_nn _)
      exact mul_le_mul_of_nonneg_left hproj (by positivity)
    have htb' : ((j + 2 : ℕ) : ℝ) * (m : ℝ) ^ (j + 2) * ‖p (j + 2)‖ * ρ ^ (j + 1) * ‖u - v‖ ≤
        (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) * ρ *
          ‖u - v‖ := by
      have htb_cast : ((j + 2 : ℕ) : ℝ) * (m : ℝ) ^ (j + 2) * ‖p (j + 2)‖ * ρ ^ (j + 1) ≤
          (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * (((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) * ρ := by
        simpa [Nat.cast_add, Nat.cast_ofNat] using htb
      exact mul_le_mul_of_nonneg_right htb_cast (norm_nonneg _)
    exact hdiff.trans (hpre.trans htb')
  have hnorm_diff_le := norm_tsum_le_tsum_norm hs_diff
  rw [htail] at hnorm_diff_le
  exact (hnorm_diff_le.trans hmaj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCl_le_CN hρ_nn) (norm_nonneg _))

/-- **Analytic Nemytskii lift for vector fields vanishing to first order at `0`.**
For any `f : (Fin m → ℝ) → (Fin n → ℝ)` that is real-analytic at `0` with `f 0 = 0` and
`fderiv ℝ f 0 = 0`, there exist a formal power series `p`, radius `ρ₀ > 0`, and constant `C_N > 0`
such that `analyticSeriesWiener p` defines a Nemytskii operator on the closed ball `‖u‖ ≤ ρ₀`
of `Fin m → ODE.WienerPeriodic k` (simultaneously for every regularity order `k : ℕ`) enjoying:
1. real-symmetry preservation;
2. quadratic norm estimate `‖analyticSeriesWiener p u‖ ≤ C_N * ρ ^ 2`;
3. local Lipschitz estimate
   `‖analyticSeriesWiener p u - analyticSeriesWiener p v‖ ≤ C_N * ρ * ‖u - v‖`;
4. exact pointwise Fourier evaluation
   `evalFourierReal (analyticSeriesWiener p u i) s = f (evalFourierReal (u ·) s) i`;
5. compatibility with `ODE.embedWiener`. -/
theorem exists_analyticWienerLift {m n : ℕ}
    (f : (Fin m → ℝ) → (Fin n → ℝ))
    (hf_an : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) (hf1 : fderiv ℝ f 0 = 0) :
    ∃ (p : FormalMultilinearSeries ℝ (Fin m → ℝ) (Fin n → ℝ)) (ρ₀ C_N : ℝ),
      0 < ρ₀ ∧ 0 < C_N ∧
      (∀ k : ℕ, ∀ u : Fin m → WienerPeriodic k,
        (∀ j, IsRealSymm (u j)) → ‖u‖ ≤ ρ₀ →
        ∀ i, IsRealSymm (analyticSeriesWiener p u i)) ∧
      (∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : Fin m → WienerPeriodic k,
        ‖u‖ ≤ ρ → ‖analyticSeriesWiener p u‖ ≤ C_N * ρ ^ 2) ∧
      (∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u v : Fin m → WienerPeriodic k,
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        ‖analyticSeriesWiener p u - analyticSeriesWiener p v‖ ≤ C_N * ρ * ‖u - v‖) ∧
      (∀ k : ℕ, ∀ u : Fin m → WienerPeriodic k,
        (∀ j, IsRealSymm (u j)) → ‖u‖ ≤ ρ₀ →
        ∀ i s, evalFourierReal (analyticSeriesWiener p u i) s =
          f (fun j ↦ evalFourierReal (u j) s) i) ∧
      (∀ k : ℕ, ∀ u : Fin m → WienerPeriodic (k + 1),
        ‖u‖ ≤ ρ₀ → ∀ i,
        embedWiener k (analyticSeriesWiener p u i) =
          analyticSeriesWiener p (fun j ↦ embedWiener k (u j)) i) := by
  obtain ⟨p, R, hp⟩ := hf_an
  have hp0 : p 0 = 0 := by
    ext v i
    have h0 := hp.coeff_zero v
    rw [hf0] at h0
    simpa using congrFun h0 i
  have hp1 : p 1 = 0 := by
    have hfd : fderiv ℝ f 0 = continuousMultilinearCurryFin1 ℝ (Fin m → ℝ) (Fin n → ℝ) (p 1) :=
      hp.hasFPowerSeriesAt.fderiv_eq
    rw [hf1] at hfd
    exact (continuousMultilinearCurryFin1 ℝ (Fin m → ℝ) (Fin n → ℝ)).injective
      (by simpa using hfd.symm)
  obtain ⟨r₀, hr₀_pos_e, hr₀_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr₀_pos : 0 < r₀ := ENNReal.coe_pos.mp hr₀_pos_e
  obtain ⟨C₀, hC₀_pos, hbd⟩ := p.norm_mul_pow_le_of_lt_radius (hr₀_lt.trans_le hp.r_le)
  let ρ₀ : ℝ := if m = 0 then min 1 ((r₀ : ℝ) / 2) else (r₀ : ℝ) / (2 * (m : ℝ))
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    split_ifs with hm
    · exact lt_min zero_lt_one (half_pos hr₀_pos)
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      positivity
  have hρ₀_le_half : (m : ℝ) * ρ₀ ≤ (1 / 2 : ℝ) * (r₀ : ℝ) := by
    dsimp [ρ₀]
    split_ifs with hm
    · subst hm; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have : (m : ℝ) * ((r₀ : ℝ) / (2 * (m : ℝ))) = (1 / 2 : ℝ) * (r₀ : ℝ) := by
        field_simp [hm_pos.ne']
      linarith
  have hρ₀_lt_R : ENNReal.ofReal ρ₀ < R := by
    have hle : ρ₀ ≤ (r₀ : ℝ) / 2 := by
      dsimp [ρ₀]
      split_ifs with hm
      · exact min_le_right _ _
      · have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hm)
        exact div_le_div_of_nonneg_left (hr₀_pos.le) (by positivity) (by linarith)
    have hlt_r₀ : ENNReal.ofReal ρ₀ < (r₀ : ℝ≥0∞) := by
      have : ρ₀ < (r₀ : ℝ) := lt_of_le_of_lt hle (by linarith [show (0 : ℝ) < r₀ from hr₀_pos])
      rw [← ENNReal.ofReal_coe_nnreal (p := r₀)]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr this
    exact hlt_r₀.trans hr₀_lt
  have hgeom_hasSum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert h using 1; norm_num
  have hmul_geom_hasSum : HasSum (fun k : ℕ ↦ ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k) 6 := by
    have h1 : HasSum (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) 2 := by
      have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      convert h using 1; norm_num
    have h2 : HasSum (fun k : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ k) 4 := by
      convert hgeom_hasSum.mul_left 2 using 1; norm_num
    convert h1.add h2 using 1
    · ext k; ring
    · norm_num
  let C_q : ℝ := (C₀ / (2 * ρ₀ ^ 2)) * 2
  let C_l : ℝ := (C₀ * (m : ℝ) / (2 * (r₀ : ℝ) * ρ₀)) * 6
  let C_N : ℝ := max C_q C_l + 1
  have hC_N_pos : 0 < C_N := by
    have h1 : 0 ≤ C_q := by positivity
    have h3 : 0 ≤ C_l := by positivity
    linarith [le_max_left C_q C_l]
  have hsum_all := lift_summable_norm p hr₀_pos hC₀_pos hbd ρ₀ hρ₀_le_half hρ₀_pos
    hgeom_hasSum.summable
  refine ⟨p, ρ₀, C_N, hρ₀_pos, hC_N_pos, ?_,
    lift_quad_bound p hr₀_pos hC₀_pos hbd ρ₀ hρ₀_le_half hρ₀_pos hp0 hp1 hgeom_hasSum C_N
      (le_add_of_le_of_nonneg (le_max_left C_q C_l) zero_le_one),
    lift_lip_bound p hr₀_pos hC₀_pos hbd ρ₀ hρ₀_le_half hρ₀_pos hp0 hp1 hgeom_hasSum.summable
      hmul_geom_hasSum C_N (le_add_of_le_of_nonneg (le_max_right C_q C_l) zero_le_one), ?_, ?_⟩
  · intro k u hu_real hu_norm i
    rw [analyticSeriesWiener_def]
    exact isRealSymm_tsum (hsum_all k hρ₀_pos.le le_rfl u hu_norm i).of_norm fun d ↦
      isRealSymm_multilinearWiener _ hu_real
  · intro k u hu_real hu_norm i s
    let x : Fin m → ℝ := fun j ↦ evalFourierReal (u j) s
    have hx_norm : ‖x‖ ≤ ρ₀ := (pi_norm_le_iff_of_nonneg hρ₀_pos.le).mpr fun j ↦
      (abs_evalFourierReal_le (u j) s).trans ((norm_le_pi_norm u j).trans hu_norm)
    have hx_eball : x ∈ Metric.eball (0 : Fin m → ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      exact (calc ‖x‖ₑ = ENNReal.ofReal ‖x‖ := (ofReal_norm x).symm
        _ ≤ ENNReal.ofReal ρ₀ := ENNReal.ofReal_le_ofReal hx_norm).trans_lt hρ₀_lt_R
    have hsum_f : HasSum (fun d : ℕ ↦ p d (fun _ ↦ x) i) (f x i) := by
      have hhas := hp.hasSum hx_eball; rw [zero_add] at hhas
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasSum hhas
    have hsum_w := (hsum_all k hρ₀_pos.le le_rfl u hu_norm i).of_norm
    have hC_eval : evalFourier (analyticSeriesWiener p u i) s =
        ∑' d : ℕ, evalFourier (multilinearWiener (projMultilinear p i d) u) s :=
      evalFourier_tsum hsum_w s
    have hterm_eq : ∀ d : ℕ, evalFourier (multilinearWiener (projMultilinear p i d) u) s =
        ((p d (fun _ ↦ x) i : ℝ) : ℂ) := fun d ↦ by
      rw [← ofReal_evalFourierReal (isRealSymm_multilinearWiener _ hu_real) s,
        evalFourierReal_multilinearWiener _ hu_real s]
      rfl
    have hC_rhs : evalFourier (analyticSeriesWiener p u i) s = ((f x i : ℝ) : ℂ) := by
      rw [hC_eval]; simp_rw [hterm_eq]
      change (∑' d : ℕ, Complex.ofRealCLM (p d (fun _ ↦ x) i)) = Complex.ofRealCLM (f x i)
      rw [← Complex.ofRealCLM.map_tsum hsum_f.summable, hsum_f.tsum_eq]
    rw [evalFourierReal_def, hC_rhs, Complex.ofReal_re]
  · intro k u hu_norm i
    have hsum_w := (hsum_all (k + 1) hρ₀_pos.le le_rfl u hu_norm i).of_norm
    change (embedWiener k) (∑' d : ℕ, multilinearWiener (projMultilinear p i d) u) =
      ∑' d : ℕ, multilinearWiener (projMultilinear p i d) (fun j ↦ embedWiener k (u j))
    rw [(embedWiener k).map_tsum hsum_w]
    exact tsum_congr fun d ↦ embedWiener_multilinearWiener _ u

/-- Paired analytic Nemytskii lift for nonlinearities
`N : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) → (Fin n → ℝ)` satisfying `AnalyticAt ℝ N (0, 0)`,
`N (0, 0) = 0`, and `fderiv ℝ N (0, 0) = 0`. -/
theorem exists_analyticWienerLift_prod {m₁ m₂ n : ℕ}
    (N : (Fin m₁ → ℝ) × (Fin m₂ → ℝ) → (Fin n → ℝ))
    (hN_an : AnalyticAt ℝ N (0, 0)) (hN0 : N (0, 0) = 0) (hN1 : fderiv ℝ N (0, 0) = 0) :
    ∃ (N_W : ∀ k : ℕ, (Fin m₁ → WienerPeriodic k) → (Fin m₂ → WienerPeriodic k) →
        (Fin n → WienerPeriodic k)) (ρ₀ C_N : ℝ),
      0 < ρ₀ ∧ 0 < C_N ∧
      (∀ k : ℕ, ∀ (u : Fin m₁ → WienerPeriodic k) (v : Fin m₂ → WienerPeriodic k),
        (∀ i, IsRealSymm (u i)) → (∀ i, IsRealSymm (v i)) →
        max ‖u‖ ‖v‖ ≤ ρ₀ → ∀ i, IsRealSymm (N_W k u v i)) ∧
      (∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ →
        ∀ (u : Fin m₁ → WienerPeriodic k) (v : Fin m₂ → WienerPeriodic k),
        max ‖u‖ ‖v‖ ≤ ρ → ‖N_W k u v‖ ≤ C_N * ρ ^ 2) ∧
      (∀ k : ℕ, ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ ρ₀ →
        ∀ (u₁ : Fin m₁ → WienerPeriodic k) (v₁ : Fin m₂ → WienerPeriodic k)
          (u₂ : Fin m₁ → WienerPeriodic k) (v₂ : Fin m₂ → WienerPeriodic k),
        max ‖u₁‖ ‖v₁‖ ≤ ρ → max ‖u₂‖ ‖v₂‖ ≤ ρ →
        ‖N_W k u₁ v₁ - N_W k u₂ v₂‖ ≤ C_N * ρ * max ‖u₁ - u₂‖ ‖v₁ - v₂‖) ∧
      (∀ k : ℕ, ∀ (u : Fin m₁ → WienerPeriodic k) (v : Fin m₂ → WienerPeriodic k),
        (∀ i, IsRealSymm (u i)) → (∀ i, IsRealSymm (v i)) →
        max ‖u‖ ‖v‖ ≤ ρ₀ → ∀ i s,
        evalFourierReal (N_W k u v i) s =
          N (fun j ↦ evalFourierReal (u j) s, fun j ↦ evalFourierReal (v j) s) i) := by
  let e := (prodFinAppendEquiv m₁ m₂).symm
  let f : (Fin (m₁ + m₂) → ℝ) → (Fin n → ℝ) := fun w ↦ N (e w)
  have hf_an : AnalyticAt ℝ f 0 := by
    have he0 : e 0 = (0, 0) := map_zero e
    exact (he0 ▸ hN_an).comp (e.toContinuousLinearEquiv.analyticAt 0)
  have hf0 : f 0 = 0 := by
    have he0 : e 0 = (0, 0) := map_zero e
    simp [f, he0, hN0]
  have hf1 : fderiv ℝ f 0 = 0 := by
    have he0 : e 0 = (0, 0) := map_zero e
    have he_diff : HasFDerivAt (fun w ↦ e w) (e : (Fin (m₁ + m₂) → ℝ) →L[ℝ] _) 0 :=
      e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hN_diff : HasFDerivAt N (fderiv ℝ N (0, 0)) (e 0) := by
      rw [he0]; exact hN_an.differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt f ((fderiv ℝ N (0, 0)).comp (e : (Fin (m₁ + m₂) → ℝ) →L[ℝ] _)) 0 :=
      hN_diff.comp 0 he_diff
    rw [hcomp.fderiv, hN1]
    simp
  obtain ⟨p, ρ₀, C_N, hρ₀, hC_N, hsymm, hquad, hlip, heval, _⟩ :=
    exists_analyticWienerLift f hf_an hf0 hf1
  refine ⟨fun k u v ↦ analyticSeriesWiener p (Fin.addCases u v : Fin (m₁ + m₂) → _),
    ρ₀, C_N, hρ₀, hC_N, ?_, ?_, ?_, ?_⟩
  · intro k u v hu hv hmax i
    let uv : Fin (m₁ + m₂) → WienerPeriodic k := Fin.addCases u v
    refine hsymm k uv (isRealSymm_fin_addCases hu hv) ?_ i
    rwa [norm_fin_addCases]
  · intro k ρ hρ_nn hρ_le u v hmax
    let uv : Fin (m₁ + m₂) → WienerPeriodic k := Fin.addCases u v
    refine hquad k hρ_nn hρ_le uv ?_
    rwa [norm_fin_addCases]
  · intro k ρ hρ_nn hρ_le u₁ v₁ u₂ v₂ h1 h2
    let uv₁ : Fin (m₁ + m₂) → WienerPeriodic k := Fin.addCases u₁ v₁
    let uv₂ : Fin (m₁ + m₂) → WienerPeriodic k := Fin.addCases u₂ v₂
    have h1' : ‖uv₁‖ ≤ ρ := by rwa [norm_fin_addCases]
    have h2' : ‖uv₂‖ ≤ ρ := by rwa [norm_fin_addCases]
    have hsub : uv₁ - uv₂ = (Fin.addCases (u₁ - u₂) (v₁ - v₂) : Fin (m₁ + m₂) → _) :=
      (fin_addCases_sub u₁ u₂ v₁ v₂).symm
    have hnorm_diff : ‖uv₁ - uv₂‖ = max ‖u₁ - u₂‖ ‖v₁ - v₂‖ := by
      rw [hsub, norm_fin_addCases, Prod.norm_def]
    simpa only [hnorm_diff] using hlip k hρ_nn hρ_le uv₁ uv₂ h1' h2'
  · intro k u v hu hv hmax i s
    let uv : Fin (m₁ + m₂) → WienerPeriodic k := Fin.addCases u v
    have hmax' : ‖uv‖ ≤ ρ₀ := by rwa [norm_fin_addCases]
    have hev := heval k uv (isRealSymm_fin_addCases hu hv) hmax' i s
    rw [hev]
    change N (e (fun j ↦ evalFourierReal (uv j) s)) i = _
    refine congrArg (fun q ↦ N q i) (Prod.ext ?_ ?_) <;> ext j <;> simp [e, uv]

end PowerSeriesLift

end PaperLib.Analysis.ODE.DelayDifferential
