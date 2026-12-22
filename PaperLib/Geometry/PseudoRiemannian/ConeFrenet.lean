/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.LightlikeCone

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lightlike Cone Frenet Curves in Lorentzian Space

This module defines unit-speed regular curves $x : I \to \mathbb{Q}^{n+1} \subset E_1^{n+2}$
($n \ge 2$) on the lightlike cone equipped with an asymptotic orthonormal moving frame
`(x, y, V₀, ..., V_{n-1})`, cone curvatures `κ` and torsions `τ`, and the lightlike cone Frenet
equations, together with causal properties, differentiability API, metric compatibility, scalar
inner-product differential equations against constant ambient vectors, and a non-vacuity witness
in every dimension `n ≥ 2`, verified under standard Lean axioms.

## Main definitions

- `PseudoEuclidean.LightlikeConeFrenetCurve`: structure packaging an asymptotic orthonormal frame
  curve, curvatures `κ` and `τ`, differentiability, and the lightlike cone Frenet equations.
- `PseudoEuclidean.LightlikeConeFrenetCurve.x`, `PseudoEuclidean.LightlikeConeFrenetCurve.y`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.V`, and `@[simp]` lemmas `x_def`, `y_def`, `V_def`.

## Main results

- `PseudoEuclidean.LightlikeConeFrenetCurve.x_mem_lightlikeCone`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.unit_speed`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.isNull_x`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.isNull_y`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.isSpacelike_V`: causal properties of the frame.
- `PseudoEuclidean.LightlikeConeFrenetCurve.x_differentiableAt`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.y_differentiableAt`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.V_differentiableAt`: differentiability on `I`.
- `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_x_inner_V_first`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_y_inner_V`: metric compatibility identities.
- `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_inner_W_x`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_inner_W_y`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_inner_W_V_first`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_inner_W_V_mid`,
  `PseudoEuclidean.LightlikeConeFrenetCurve.deriv_inner_W_V_last`: ambient pairing ODEs.
- `PseudoEuclidean.exists_lightlikeConeFrenetCurve`: non-vacuity witness for every `n ≥ 2`.

## References

* Fatma Almaz, Handan Oztekin, *A review on the Vn-slant helices in lightlike cone Qn+1 En+2*,
  arXiv:2510.20396 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace PseudoEuclidean

/-! ### 1. Lightlike Cone Frenet Curves -/

/-- A unit-speed regular curve `x : I → ℚ^{n+1} ⊂ E_1^{n+2}` (`n ≥ 2`) equipped with an
asymptotic orthonormal moving frame `frame`, cone curvatures `κ` and torsions `τ`,
differentiability on `I`, and the lightlike cone Frenet equations. -/
structure LightlikeConeFrenetCurve (n : ℕ) (I : Set ℝ) where
  dim_ge_two : 2 ≤ n
  /-- Asymptotic orthonormal moving frame along the curve. -/
  frame : ℝ → AsymptoticOrthoFrame n
  /-- Cone curvature functions `κ₁, ..., κₙ` (0-indexed by `Fin n`). -/
  κ : Fin n → ℝ → ℝ
  /-- Cone torsion functions `τ₁, ..., τ_{n-1}` (0-indexed by `Fin (n - 1)`). -/
  τ : Fin (n - 1) → ℝ → ℝ
  x_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ (frame t).x) s
  y_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ (frame t).y) s
  V_diff : ∀ i : Fin n, ∀ s ∈ I, DifferentiableAt ℝ (fun t ↦ (frame t).V i) s
  deriv_x : ∀ s ∈ I, deriv (fun t ↦ (frame t).x) s = (frame s).V ⟨0, by omega⟩
  deriv_V_first : ∀ s ∈ I,
    deriv (fun t ↦ (frame t).V ⟨0, by omega⟩) s =
      κ ⟨0, by omega⟩ s • (frame s).x - (frame s).y +
        τ ⟨0, by omega⟩ s • (frame s).V ⟨1, by omega⟩
  deriv_V_mid : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n), ∀ s ∈ I,
    deriv (fun t ↦ (frame t).V ⟨i, by omega⟩) s =
      κ ⟨i, by omega⟩ s • (frame s).x - τ ⟨i - 1, by omega⟩ s • (frame s).V ⟨i - 1, by omega⟩ +
        τ ⟨i, by omega⟩ s • (frame s).V ⟨i + 1, by omega⟩
  deriv_V_last : ∀ s ∈ I,
    deriv (fun t ↦ (frame t).V ⟨n - 1, by omega⟩) s =
      κ ⟨n - 1, by omega⟩ s • (frame s).x - τ ⟨n - 2, by omega⟩ s • (frame s).V ⟨n - 2, by omega⟩
  deriv_y : ∀ s ∈ I, deriv (fun t ↦ (frame t).y) s = -∑ i : Fin n, κ i s • (frame s).V i

namespace LightlikeConeFrenetCurve

variable {n : ℕ} {I : Set ℝ} (C : LightlikeConeFrenetCurve n I)

/-- The cone curve `x(s)` of `C`. -/
@[expose] def x (s : ℝ) : Fin (n + 2) → ℝ := (C.frame s).x

/-- Definitional unfolding of `LightlikeConeFrenetCurve.x`. -/
@[simp] theorem x_def (s : ℝ) : C.x s = (C.frame s).x := rfl

/-- The transversal null vector curve `y(s)` of `C`. -/
@[expose] def y (s : ℝ) : Fin (n + 2) → ℝ := (C.frame s).y

/-- Definitional unfolding of `LightlikeConeFrenetCurve.y`. -/
@[simp] theorem y_def (s : ℝ) : C.y s = (C.frame s).y := rfl

/-- The `i`-th spacelike frame vector field `Vᵢ(s)` along `C`. -/
@[expose] def V (i : Fin n) (s : ℝ) : Fin (n + 2) → ℝ := (C.frame s).V i

/-- Definitional unfolding of `LightlikeConeFrenetCurve.V`. -/
@[simp] theorem V_def (i : Fin n) (s : ℝ) : C.V i s = (C.frame s).V i := rfl

/-! ### 2. Causal Properties and Differentiability -/

/-- Every point `C.x s` lies on the lightlike cone `ℚ^{n+1}`. -/
theorem x_mem_lightlikeCone (s : ℝ) : C.x s ∈ lightlikeCone n :=
  mem_lightlikeCone_iff.mpr (C.frame s).x_null

/-- Unit-speed condition `⟨V₀(s), V₀(s)⟩ = 1` for the velocity vector `x'(s) = V₀(s)`. -/
theorem unit_speed (s : ℝ) :
    lorentzInner n (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s)
      (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) = 1 :=
  (C.frame s).V_inner_self ⟨0, by have := C.dim_ge_two; omega⟩

/-- `C.x s` is a null vector in `E_1^{n+2}`. -/
theorem isNull_x (s : ℝ) : (lorentzBilin n).IsNull (C.x s) :=
  (C.frame s).isNull_x

/-- `C.y s` is a null vector in `E_1^{n+2}`. -/
theorem isNull_y (s : ℝ) : (lorentzBilin n).IsNull (C.y s) :=
  (C.frame s).isNull_y

/-- Each frame vector `C.V i s` is spacelike in `E_1^{n+2}`. -/
theorem isSpacelike_V (i : Fin n) (s : ℝ) : (lorentzBilin n).IsSpacelike (C.V i s) :=
  (C.frame s).isSpacelike_V i

/-- Differentiability of `C.x` at every `s ∈ I`. -/
theorem x_differentiableAt {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ C.x s :=
  C.x_diff s hs

/-- Differentiability of `C.y` at every `s ∈ I`. -/
theorem y_differentiableAt {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ C.y s :=
  C.y_diff s hs

/-- Differentiability of `C.V i` at every `s ∈ I`. -/
theorem V_differentiableAt (i : Fin n) {s : ℝ} (hs : s ∈ I) : DifferentiableAt ℝ (C.V i) s :=
  C.V_diff i s hs

/-! ### 3. Metric Compatibility and Ambient Pairings -/

/-- Metric compatibility `⟨x'(s), V₀(s)⟩ + ⟨x(s), V₀'(s)⟩ = 0` from the cone Frenet equations. -/
theorem deriv_x_inner_V_first {s : ℝ} (hs : s ∈ I) :
    lorentzInner n (deriv C.x s) (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) +
      lorentzInner n (C.x s) (deriv (C.V ⟨0, by have := C.dim_ge_two; omega⟩) s) = 0 := by
  have h0 : 0 < n := by have := C.dim_ge_two; omega
  have hx' : deriv C.x s = (C.frame s).V ⟨0, h0⟩ := C.deriv_x s hs
  have hV0' : deriv (C.V ⟨0, h0⟩) s =
      C.κ ⟨0, h0⟩ s • (C.frame s).x - (C.frame s).y +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s •
          (C.frame s).V ⟨1, by have := C.dim_ge_two; omega⟩ :=
    C.deriv_V_first s hs
  rw [hx', hV0', C.x_def, C.V_def, lorentzInner_add_right, lorentzInner_sub_right,
    lorentzInner_smul_right, lorentzInner_smul_right, (C.frame s).V_inner_self ⟨0, h0⟩,
    (C.frame s).x_null, (C.frame s).x_inner_y, (C.frame s).x_inner_V]
  ring

/-- Metric compatibility `⟨y'(s), Vᵢ(s)⟩ + ⟨y(s), Vᵢ'(s)⟩ = 0` from the cone Frenet equations. -/
theorem deriv_y_inner_V (i : Fin n) {s : ℝ} (hs : s ∈ I) :
    lorentzInner n (deriv C.y s) (C.V i s) +
      lorentzInner n (C.y s) (deriv (C.V i) s) = 0 := by
  have h2 : 2 ≤ n := C.dim_ge_two
  have hi_lt : i.val < n := i.isLt
  have h1 : lorentzInner n (deriv C.y s) (C.V i s) = -C.κ i s := by
    rw [show deriv C.y s = -∑ j : Fin n, C.κ j s • (C.frame s).V j from C.deriv_y s hs,
      C.V_def, lorentzInner_neg_left, lorentzInner_sum_left, Finset.sum_eq_single i]
    · rw [lorentzInner_smul_left, (C.frame s).V_inner_self i, mul_one]
    · intro j _ hji
      rw [lorentzInner_smul_left, (C.frame s).V_inner_of_ne hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h2_eq : lorentzInner n (C.y s) (deriv (C.V i) s) = C.κ i s := by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq, show deriv (C.V ⟨0, by omega⟩) s =
        C.κ ⟨0, by omega⟩ s • (C.frame s).x - (C.frame s).y +
          C.τ ⟨0, by omega⟩ s • (C.frame s).V ⟨1, by omega⟩ from C.deriv_V_first s hs,
        C.y_def, lorentzInner_add_right, lorentzInner_sub_right, lorentzInner_smul_right,
        lorentzInner_smul_right, (C.frame s).y_inner_x, (C.frame s).y_null,
        (C.frame s).y_inner_V]
      ring
    · by_cases hilast : i.val + 1 < n
      · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
        have hi_eq : (⟨i.val, by omega⟩ : Fin n) = i := Fin.eta i _
        have hV' : deriv (C.V i) s =
            C.κ ⟨i.val, by omega⟩ s • (C.frame s).x -
              C.τ ⟨i.val - 1, by omega⟩ s • (C.frame s).V ⟨i.val - 1, by omega⟩ +
              C.τ ⟨i.val, by omega⟩ s • (C.frame s).V ⟨i.val + 1, by omega⟩ :=
          C.deriv_V_mid i.val hi1 hilast s hs
        have hκ : C.κ ⟨i.val, by omega⟩ s = C.κ i s := congrArg (fun j ↦ C.κ j s) hi_eq
        rw [hV', hκ, C.y_def, lorentzInner_add_right, lorentzInner_sub_right,
          lorentzInner_smul_right, lorentzInner_smul_right, lorentzInner_smul_right,
          (C.frame s).y_inner_x, (C.frame s).y_inner_V, (C.frame s).y_inner_V]
        ring
      · have hn1 : i.val = n - 1 := by omega
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hn1
        rw [hi_eq, show deriv (C.V ⟨n - 1, by omega⟩) s =
          C.κ ⟨n - 1, by omega⟩ s • (C.frame s).x -
            C.τ ⟨n - 2, by omega⟩ s • (C.frame s).V ⟨n - 2, by omega⟩ from C.deriv_V_last s hs,
          C.y_def, lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_smul_right,
          (C.frame s).y_inner_x, (C.frame s).y_inner_V]
        ring
  rw [h1, h2_eq, neg_add_cancel]

/-- Derivative of `t ↦ ⟨W, x(t)⟩` for a constant ambient vector `W ∈ E_1^{n+2}`. -/
theorem deriv_inner_W_x (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.x t)) s =
      lorentzInner n W (C.V ⟨0, by have := C.dim_ge_two; omega⟩ s) := by
  rw [deriv_lorentzInner_right n W (C.x_differentiableAt hs)]
  exact congrArg (lorentzInner n W) (C.deriv_x s hs)

/-- Derivative of `t ↦ ⟨W, y(t)⟩` for a constant ambient vector `W ∈ E_1^{n+2}`. -/
theorem deriv_inner_W_y (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.y t)) s =
      -∑ i : Fin n, C.κ i s * lorentzInner n W (C.V i s) := by
  rw [deriv_lorentzInner_right n W (C.y_differentiableAt hs),
    show deriv C.y s = -∑ i : Fin n, C.κ i s • C.V i s from C.deriv_y s hs,
    lorentzInner_neg_right, lorentzInner_sum_right]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ lorentzInner_smul_right n (C.κ i s) W (C.V i s)

/-- Derivative of `t ↦ ⟨W, V₀(t)⟩` for a constant ambient vector `W ∈ E_1^{n+2}`. -/
theorem deriv_inner_W_V_first (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨0, by have := C.dim_ge_two; omega⟩ t)) s =
      C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s * lorentzInner n W (C.x s) -
        lorentzInner n W (C.y s) +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s *
          lorentzInner n W (C.V ⟨1, by have := C.dim_ge_two; omega⟩ s) := by
  rw [deriv_lorentzInner_right n W (C.V_differentiableAt _ hs),
    show deriv (C.V ⟨0, by have := C.dim_ge_two; omega⟩) s =
      C.κ ⟨0, by have := C.dim_ge_two; omega⟩ s • C.x s - C.y s +
        C.τ ⟨0, by have := C.dim_ge_two; omega⟩ s •
          C.V ⟨1, by have := C.dim_ge_two; omega⟩ s from C.deriv_V_first s hs,
    lorentzInner_add_right, lorentzInner_sub_right, lorentzInner_smul_right,
    lorentzInner_smul_right]

/-- Derivative of `t ↦ ⟨W, Vᵢ(t)⟩` (`1 ≤ i`, `i + 1 < n`) for constant `W ∈ E_1^{n+2}`. -/
theorem deriv_inner_W_V_mid (W : Fin (n + 2) → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n)
    {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨i, by omega⟩ t)) s =
      C.κ ⟨i, by omega⟩ s * lorentzInner n W (C.x s) -
        C.τ ⟨i - 1, by omega⟩ s * lorentzInner n W (C.V ⟨i - 1, by omega⟩ s) +
        C.τ ⟨i, by omega⟩ s * lorentzInner n W (C.V ⟨i + 1, by omega⟩ s) := by
  rw [deriv_lorentzInner_right n W (C.V_differentiableAt _ hs),
    show deriv (C.V ⟨i, by omega⟩) s =
      C.κ ⟨i, by omega⟩ s • C.x s - C.τ ⟨i - 1, by omega⟩ s • C.V ⟨i - 1, by omega⟩ s +
        C.τ ⟨i, by omega⟩ s • C.V ⟨i + 1, by omega⟩ s from C.deriv_V_mid i hi1 hi2 s hs,
    lorentzInner_add_right, lorentzInner_sub_right, lorentzInner_smul_right,
    lorentzInner_smul_right, lorentzInner_smul_right]

/-- Derivative of `t ↦ ⟨W, V_{n-1}(t)⟩` for a constant ambient vector `W ∈ E_1^{n+2}`. -/
theorem deriv_inner_W_V_last (W : Fin (n + 2) → ℝ) {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ lorentzInner n W (C.V ⟨n - 1, by have := C.dim_ge_two; omega⟩ t)) s =
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s * lorentzInner n W (C.x s) -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s *
          lorentzInner n W (C.V ⟨n - 2, by have := C.dim_ge_two; omega⟩ s) := by
  rw [deriv_lorentzInner_right n W (C.V_differentiableAt _ hs),
    show deriv (C.V ⟨n - 1, by have := C.dim_ge_two; omega⟩) s =
      C.κ ⟨n - 1, by have := C.dim_ge_two; omega⟩ s • C.x s -
        C.τ ⟨n - 2, by have := C.dim_ge_two; omega⟩ s •
          C.V ⟨n - 2, by have := C.dim_ge_two; omega⟩ s from C.deriv_V_last s hs,
    lorentzInner_sub_right, lorentzInner_smul_right, lorentzInner_smul_right]

end LightlikeConeFrenetCurve

/-! ### 4. Non-Vacuity Witness -/

section Witness

private def eCoord (n k : ℕ) (hk : k < n + 1) : Fin (n + 2) → ℝ :=
  Pi.single ⟨k, by omega⟩ 1

private def eLast (n : ℕ) : Fin (n + 2) → ℝ :=
  Pi.single (Fin.last (n + 1)) 1

private lemma lorentzSign_of_lt {n k : ℕ} (hk : k < n + 1) :
    lorentzSign n ⟨k, by omega⟩ = 1 := by
  rw [lorentzSign_def, pseudoEuclideanSign_apply, ite_eq_left_iff]
  intro h; exfalso; simp at h; omega

private lemma lorentzInner_eCoord_eCoord {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1) :
    lorentzInner n (eCoord n a ha) (eCoord n b hb) = if a = b then 1 else 0 := by
  rw [eCoord, eCoord, lorentzInner_def, signedInner_pi_single]
  by_cases hab : a = b
  · subst hab; simp [lorentzSign_of_lt ha]
  · have hab' : (⟨a, by omega⟩ : Fin (n + 2)) ≠ ⟨b, by omega⟩ :=
      fun h ↦ hab (congrArg Fin.val h)
    simp [hab, hab']

private lemma lorentzInner_eCoord_eLast {n a : ℕ} (ha : a < n + 1) :
    lorentzInner n (eCoord n a ha) (eLast n) = 0 := by
  rw [eCoord, eLast, lorentzInner_def, signedInner_pi_single]
  have hne : (⟨a, by omega⟩ : Fin (n + 2)) ≠ Fin.last (n + 1) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [hne]

private lemma lorentzInner_eLast_eCoord {n b : ℕ} (hb : b < n + 1) :
    lorentzInner n (eLast n) (eCoord n b hb) = 0 := by
  rw [lorentzInner_comm, lorentzInner_eCoord_eLast hb]

private lemma lorentzInner_eLast_self (n : ℕ) :
    lorentzInner n (eLast n) (eLast n) = -1 := by
  rw [eLast, lorentzInner_def, signedInner_pi_single]; simp

private noncomputable def witnessFrame (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    AsymptoticOrthoFrame n where
  x := Real.cos s • eCoord n 0 (by omega) + Real.sin s • eCoord n 1 (by omega) + eLast n
  y := (2 : ℝ)⁻¹ •
    (Real.cos s • eCoord n 0 (by omega) + Real.sin s • eCoord n 1 (by omega) - eLast n)
  V i := if i = ⟨0, by omega⟩ then
    (-Real.sin s) • eCoord n 0 (by omega) + Real.cos s • eCoord n 1 (by omega)
    else eCoord n (i.val + 1) (by have hi : i.val < n := i.isLt; omega)
  x_null := by
    simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_eCoord_eCoord, lorentzInner_eCoord_eLast,
      lorentzInner_eLast_eCoord, lorentzInner_eLast_self]
    norm_num
    linear_combination Real.cos_sq_add_sin_sq s
  y_null := by
    simp only [lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_sub_left,
      lorentzInner_sub_right, lorentzInner_add_left, lorentzInner_add_right,
      lorentzInner_eCoord_eCoord, lorentzInner_eCoord_eLast, lorentzInner_eLast_eCoord,
      lorentzInner_eLast_self]
    norm_num
    have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    nlinarith
  x_inner_y := by
    simp only [lorentzInner_smul_right, lorentzInner_sub_right, lorentzInner_add_left,
      lorentzInner_add_right, lorentzInner_smul_left, lorentzInner_eCoord_eCoord,
      lorentzInner_eCoord_eLast, lorentzInner_eLast_eCoord, lorentzInner_eLast_self]
    norm_num
    linear_combination (1 / 2 : ℝ) * Real.cos_sq_add_sin_sq s
  x_inner_V i := by
    by_cases hi : i = ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte, lorentzInner_add_left, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_eCoord_eCoord,
        lorentzInner_eLast_eCoord]
      norm_num; ring
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      have h0 : (0 : ℕ) ≠ i.val + 1 := by omega
      have h1 : (1 : ℕ) ≠ i.val + 1 := by omega
      simp only [hi, ↓reduceIte, lorentzInner_add_left, lorentzInner_smul_left,
        lorentzInner_eCoord_eCoord, lorentzInner_eLast_eCoord, h0, h1, ↓reduceIte]
      ring
  y_inner_V i := by
    by_cases hi : i = ⟨0, by omega⟩
    · simp only [hi, ↓reduceIte, lorentzInner_smul_left, lorentzInner_sub_left,
        lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_right,
        lorentzInner_eCoord_eCoord, lorentzInner_eLast_eCoord]
      norm_num; ring
    · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      have h0 : (0 : ℕ) ≠ i.val + 1 := by omega
      have h1 : (1 : ℕ) ≠ i.val + 1 := by omega
      simp only [hi, ↓reduceIte, lorentzInner_smul_left, lorentzInner_sub_left,
        lorentzInner_add_left, lorentzInner_eCoord_eCoord, lorentzInner_eLast_eCoord,
        h0, h1, ↓reduceIte]
      ring
  V_orthonormal i j := by
    by_cases hi : i = ⟨0, by omega⟩ <;> by_cases hj : j = ⟨0, by omega⟩
    · subst hi; subst hj
      simp only [↓reduceIte, lorentzInner_add_left, lorentzInner_add_right,
        lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_eCoord_eCoord]
      norm_num
      linear_combination Real.sin_sq_add_cos_sq s
    · subst hi
      have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj h.symm
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h))
      have h0 : (0 : ℕ) ≠ j.val + 1 := by omega
      have h1 : (1 : ℕ) ≠ j.val + 1 := by omega
      simp only [hj, h0j, ↓reduceIte, lorentzInner_add_left, lorentzInner_smul_left,
        lorentzInner_eCoord_eCoord, h0, h1]
      ring
    · subst hj
      have hi0 : i ≠ ⟨0, by omega⟩ := hi
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      have h0 : i.val + 1 ≠ 0 := by omega
      have h1 : i.val + 1 ≠ 1 := by omega
      simp only [hi0, ↓reduceIte, lorentzInner_add_right, lorentzInner_smul_right,
        lorentzInner_eCoord_eCoord, h0, h1]
      ring
    · simp only [hi, hj, ↓reduceIte, lorentzInner_eCoord_eCoord]
      by_cases hij : i = j
      · subst hij; simp
      · have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hij_val]

private lemma hasDerivAt_witness_x (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun t ↦ (witnessFrame n hn t).x)
      ((-Real.sin s) • eCoord n 0 (by omega) + Real.cos s • eCoord n 1 (by omega)) s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  have hx := (((Real.hasDerivAt_cos s).mul_const (eCoord n 0 (by omega) k)).fun_add
    ((Real.hasDerivAt_sin s).mul_const (eCoord n 1 (by omega) k))).fun_add
    (hasDerivAt_const s (eLast n k))
  simpa [witnessFrame] using hx

private lemma hasDerivAt_witness_y (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun t ↦ (witnessFrame n hn t).y)
      ((2 : ℝ)⁻¹ •
        ((-Real.sin s) • eCoord n 0 (by omega) + Real.cos s • eCoord n 1 (by omega))) s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  have hy := ((((Real.hasDerivAt_cos s).mul_const (eCoord n 0 (by omega) k)).fun_add
    ((Real.hasDerivAt_sin s).mul_const (eCoord n 1 (by omega) k))).fun_sub
    (hasDerivAt_const s (eLast n k))).const_mul (2 : ℝ)⁻¹
  simpa [witnessFrame] using hy

private lemma hasDerivAt_witness_V0 (n : ℕ) (hn : 2 ≤ n) (s : ℝ) :
    HasDerivAt (fun t ↦ (witnessFrame n hn t).V ⟨0, by omega⟩)
      ((-Real.cos s) • eCoord n 0 (by omega) + (-Real.sin s) • eCoord n 1 (by omega)) s := by
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  have hV := ((Real.hasDerivAt_sin s).neg.mul_const (eCoord n 0 (by omega) k)).fun_add
    ((Real.hasDerivAt_cos s).mul_const (eCoord n 1 (by omega) k))
  simpa [witnessFrame] using hV

/-- Non-vacuity witness for `PseudoEuclidean.LightlikeConeFrenetCurve n Set.univ` in every
dimension `n ≥ 2`, realized by the explicit unit-speed circular cone curve
`x(s) = cos s • e₀ + sin s • e₁ + e_{n+1}` with `κ₀ = -1/2`, `κᵢ = 0` (`i ≥ 1`), `τⱼ = 0`. -/
theorem exists_lightlikeConeFrenetCurve (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (LightlikeConeFrenetCurve n Set.univ) := by
  refine ⟨{
    dim_ge_two := hn
    frame := witnessFrame n hn
    κ := fun i _ ↦ if i = ⟨0, by omega⟩ then -(2 : ℝ)⁻¹ else 0
    τ := fun _ _ ↦ 0
    x_diff := fun s _ ↦ (hasDerivAt_witness_x n hn s).differentiableAt
    y_diff := fun s _ ↦ (hasDerivAt_witness_y n hn s).differentiableAt
    V_diff := fun i s _ ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact (hasDerivAt_witness_V0 n hn s).differentiableAt
      · have hi_lt : i.val + 1 < n + 1 := by have h : i.val < n := i.isLt; omega
        have hconst : (fun t ↦ (witnessFrame n hn t).V i) = fun _ ↦ eCoord n (i.val + 1) hi_lt := by
          ext t k; simp [witnessFrame, hi]
        rw [hconst]
        exact differentiableAt_const _
    deriv_x := fun s _ ↦ by
      rw [(hasDerivAt_witness_x n hn s).deriv]
      simp [witnessFrame]
    deriv_V_first := fun s _ ↦ by
      rw [(hasDerivAt_witness_V0 n hn s).deriv]
      simp [witnessFrame]
      module
    deriv_V_mid := fun i hi1 hi2 s _ ↦ by
      have hi_ne : (⟨i, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hconst : (fun t ↦ (witnessFrame n hn t).V ⟨i, by omega⟩) =
          fun _ ↦ eCoord n (i + 1) (by omega) := by
        ext t k; simp [witnessFrame, hi_ne]
      rw [hconst, deriv_const]
      simp [hi_ne]
    deriv_V_last := fun s _ ↦ by
      have hi_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hconst : (fun t ↦ (witnessFrame n hn t).V ⟨n - 1, by omega⟩) =
          fun _ ↦ eCoord n (n - 1 + 1) (by omega) := by
        ext t k; simp [witnessFrame, hi_ne]
      rw [hconst, deriv_const]
      simp [hi_ne]
    deriv_y := fun s _ ↦ by
      rw [(hasDerivAt_witness_y n hn s).deriv, Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [witnessFrame]; module
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  }⟩

end Witness

end PseudoEuclidean
