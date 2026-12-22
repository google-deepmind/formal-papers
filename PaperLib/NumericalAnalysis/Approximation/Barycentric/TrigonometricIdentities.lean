module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Identities for Equispaced Barycentric Interpolation

This module develops the nodes, equispaced non-congruence lemmas, telescoping Dirichlet/conjugate
sums, discrete cosine orthogonality, and exact barycentric denominator identities underlying
Henrici's $2\pi$-periodic and the $\pi$-periodic / $\pi$-antiperiodic trigonometric barycentric
formulas on shifted equispaced grids $\phi_k = \phi_0 + \pi k / m$.

## Main declarations

* `Trigonometric.equispacedNode`, `Trigonometric.equispacedTwoPiNode`: shifted equispaced
  $\pi$-grid and $2\pi$-grid nodes, monotonicity, injectivity, and non-congruence modulo $\pi$.
* `Trigonometric.sin_two_mul_mul_sin_inv`, `Trigonometric.sin_two_mul_mul_cot`,
  `Trigonometric.sin_two_mul_add_one_mul_sin_inv`, `Trigonometric.sin_two_mul_add_one_mul_cot`:
  Dirichlet-type telescoping kernel identities.
* `Trigonometric.sum_cos_sub_two_mul_pi_div`, `Trigonometric.sum_cos_add_two_mul_pi_div`:
  discrete cosine orthogonality over $m$-th roots of unity.
* `Trigonometric.sin_mul_sum_neg_one_pow_mul_cot_of_even`,
  `Trigonometric.sin_mul_sum_neg_one_pow_mul_sin_inv_of_odd`: exact barycentric denominator
  identities.

## References

* Michael Chiwere, Grady B. Wright, *Barycentric interpolation formulas for the sphere and the
  disk*, arXiv:2410.05439 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Trigonometric

section Nodes

/-- Shifted equispaced $\pi$-interval grid nodes $\phi_k = \phi_0 + \pi k / m$ for
`k : Fin m`. -/
noncomputable def equispacedNode (m : ℕ) (φ₀ : ℝ) (k : Fin m) : ℝ :=
  φ₀ + Real.pi * (k : ℝ) / (m : ℝ)

/-- Definitional unfolding of `Trigonometric.equispacedNode`. -/
theorem equispacedNode_def (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    equispacedNode m φ₀ k = φ₀ + Real.pi * (k : ℝ) / (m : ℝ) :=
  rfl

/-- Shifted equispaced $2\pi$-interval grid nodes $\phi_k = \phi_0 + \pi k / m$ for
`k : Fin (2 * m)`. -/
noncomputable def equispacedTwoPiNode (m : ℕ) (φ₀ : ℝ) (k : Fin (2 * m)) : ℝ :=
  φ₀ + Real.pi * (k : ℝ) / (m : ℝ)

/-- Definitional unfolding of `Trigonometric.equispacedTwoPiNode`. -/
theorem equispacedTwoPiNode_def (m : ℕ) (φ₀ : ℝ) (k : Fin (2 * m)) :
    equispacedTwoPiNode m φ₀ k = φ₀ + Real.pi * (k : ℝ) / (m : ℝ) :=
  rfl

/-- When `1 ≤ m`, the shifted equispaced nodes `equispacedNode m φ₀` are strictly increasing. -/
theorem strictMono_equispacedNode {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) :
    StrictMono (equispacedNode m φ₀) := by
  intro j k hjk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hj_lt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  simp only [equispacedNode_def]
  gcongr

/-- When `1 ≤ m`, `equispacedNode m φ₀` is injective. -/
theorem injective_equispacedNode {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) :
    Function.Injective (equispacedNode m φ₀) :=
  (strictMono_equispacedNode hm φ₀).injective

/-- When `1 ≤ m`, the $2\pi$-grid nodes `equispacedTwoPiNode m φ₀` are strictly increasing. -/
theorem strictMono_equispacedTwoPiNode {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) :
    StrictMono (equispacedTwoPiNode m φ₀) := by
  intro j k hjk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hj_lt : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hjk
  simp only [equispacedTwoPiNode_def]
  gcongr

/-- When `1 ≤ m`, `equispacedTwoPiNode m φ₀` is injective. -/
theorem injective_equispacedTwoPiNode {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) :
    Function.Injective (equispacedTwoPiNode m φ₀) :=
  (strictMono_equispacedTwoPiNode hm φ₀).injective

/-- Distinct nodes `equispacedNode m φ₀ j` and `equispacedNode m φ₀ k` (`j ≠ k`) are never
congruent modulo $\pi$: `Real.sin (equispacedNode m φ₀ j - equispacedNode m φ₀ k) ≠ 0`. -/
theorem sin_equispacedNode_sub_ne_zero {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ) {j k : Fin m}
    (hjk : j ≠ k) :
    Real.sin (equispacedNode m φ₀ j - equispacedNode m φ₀ k) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff :
      equispacedNode m φ₀ j - equispacedNode m φ₀ k =
        Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ) := by
    simp only [equispacedNode_def]
    push_cast
    ring
  rw [hdiff]
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨z, hz⟩ := hsin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hz_eq : (z : ℝ) * (m : ℝ) = ((j : ℤ) - (k : ℤ) : ℤ) := by
    have hmul : (z : ℝ) * Real.pi * (m : ℝ) = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      calc
        (z : ℝ) * Real.pi * (m : ℝ) =
            (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (m : ℝ)) * (m : ℝ) := by
          rw [hz]
        _ = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := div_mul_cancel₀ _ hm_ne
    have hmul' : Real.pi * ((z : ℝ) * (m : ℝ)) = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      linarith
    exact mul_left_cancel₀ hpi hmul'
  have hz_int : z * (m : ℤ) = (j : ℤ) - (k : ℤ) := by
    exact_mod_cast hz_eq
  have hlt_abs : |(j : ℤ) - (k : ℤ)| < (m : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hne_zero : (j : ℤ) - (k : ℤ) ≠ 0 := by
    intro h0
    apply hjk
    ext
    omega
  have hdvd : (m : ℤ) ∣ |(j : ℤ) - (k : ℤ)| := (dvd_abs _ _).mpr ⟨z, by linarith⟩
  have hle : (m : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.le_of_dvd (abs_pos.mpr hne_zero) hdvd
  omega

/-- Distinct $2\pi$-grid nodes `equispacedTwoPiNode m φ₀ j` and `equispacedTwoPiNode m φ₀ k`
(`j ≠ k`) satisfy `Real.sin ((equispacedTwoPiNode m φ₀ j - equispacedTwoPiNode m φ₀ k) / 2) ≠ 0`.
-/
theorem sin_equispacedTwoPiNode_sub_div_two_ne_zero {m : ℕ} (hm : 1 ≤ m) (φ₀ : ℝ)
    {j k : Fin (2 * m)} (hjk : j ≠ k) :
    Real.sin ((equispacedTwoPiNode m φ₀ j - equispacedTwoPiNode m φ₀ k) / 2) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff :
      (equispacedTwoPiNode m φ₀ j - equispacedTwoPiNode m φ₀ k) / 2 =
        Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ)) := by
    simp only [equispacedTwoPiNode_def]
    push_cast
    ring
  rw [hdiff]
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  obtain ⟨z, hz⟩ := hsin
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm2_ne : (2 * (m : ℝ)) ≠ 0 := by positivity
  have hz_eq : (z : ℝ) * (2 * (m : ℝ)) = ((j : ℤ) - (k : ℤ) : ℤ) := by
    have hmul :
        (z : ℝ) * Real.pi * (2 * (m : ℝ)) = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      calc
        (z : ℝ) * Real.pi * (2 * (m : ℝ)) =
            (Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (2 * (m : ℝ))) * (2 * (m : ℝ)) := by
          rw [hz]
        _ = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := div_mul_cancel₀ _ hm2_ne
    have hmul' :
        Real.pi * ((z : ℝ) * (2 * (m : ℝ))) = Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      linarith
    exact mul_left_cancel₀ hpi hmul'
  have hz_int : z * (2 * (m : ℤ)) = (j : ℤ) - (k : ℤ) := by
    exact_mod_cast hz_eq
  have hlt_abs : |(j : ℤ) - (k : ℤ)| < 2 * (m : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have hne_zero : (j : ℤ) - (k : ℤ) ≠ 0 := by
    intro h0
    apply hjk
    ext
    omega
  have hdvd : (2 * (m : ℤ)) ∣ |(j : ℤ) - (k : ℤ)| := (dvd_abs _ _).mpr ⟨z, by linarith⟩
  have hle : 2 * (m : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.le_of_dvd (abs_pos.mpr hne_zero) hdvd
  omega

/-- Shifting `equispacedTwoPiNode m φ₀ k` by adding `m` adds $\pi$ to `equispacedNode m φ₀ k`. -/
theorem equispacedTwoPiNode_add_m (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    equispacedTwoPiNode m φ₀ ⟨(k : ℕ) + m, by omega⟩ = equispacedNode m φ₀ k + Real.pi := by
  by_cases hm : m = 0
  · subst hm; exact k.elim0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [equispacedTwoPiNode_def, equispacedNode_def]
  push_cast
  field_simp
  ring

/-- The first `m` nodes of `equispacedTwoPiNode m φ₀` coincide with `equispacedNode m φ₀`. -/
theorem equispacedTwoPiNode_cast_le (m : ℕ) (φ₀ : ℝ) (k : Fin m) :
    equispacedTwoPiNode m φ₀ ⟨(k : ℕ), by omega⟩ = equispacedNode m φ₀ k :=
  rfl

end Nodes

section TrigIdentities

/-- Telescoping trigonometric identity: for $\sin \beta \ne 0$,
$\sin(2 r \beta) (\sin \beta)^{-1} = 2 \sum_{j=0}^{r-1} \cos((2j + 1)\beta)$. -/
theorem sin_two_mul_mul_sin_inv (r : ℕ) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Real.sin (2 * (r : ℝ) * β) * (Real.sin β)⁻¹ =
      2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β) := by
  apply mul_right_cancel₀ hβ
  rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one]
  have hterm :
      ∀ j : ℕ,
        2 * Real.cos ((2 * (j : ℝ) + 1) * β) * Real.sin β =
          Real.sin (2 * ((j + 1 : ℕ) : ℝ) * β) - Real.sin (2 * (j : ℝ) * β) := fun j ↦ by
    rw [Real.sin_sub_sin]
    have h1 : (2 * ((j + 1 : ℕ) : ℝ) * β - 2 * (j : ℝ) * β) / 2 = β := by
      push_cast; ring
    have h2 : (2 * ((j + 1 : ℕ) : ℝ) * β + 2 * (j : ℝ) * β) / 2 = (2 * (j : ℝ) + 1) * β := by
      push_cast; ring
    rw [h1, h2]
    ring
  rw [Finset.mul_sum, Finset.sum_mul]
  have hsum :
      ∑ j ∈ Finset.range r, (2 * Real.cos ((2 * (j : ℝ) + 1) * β) * Real.sin β) =
        ∑ j ∈ Finset.range r,
          (Real.sin (2 * ((j + 1 : ℕ) : ℝ) * β) - Real.sin (2 * (j : ℝ) * β)) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  calc
    Real.sin (2 * (r : ℝ) * β) =
        Real.sin (2 * (r : ℝ) * β) - Real.sin (2 * ((0 : ℕ) : ℝ) * β) := by simp
    _ = ∑ j ∈ Finset.range r,
          (Real.sin (2 * ((j + 1 : ℕ) : ℝ) * β) - Real.sin (2 * (j : ℝ) * β)) := by
      simpa using (Finset.sum_range_sub (fun j : ℕ ↦ Real.sin (2 * (j : ℝ) * β)) r).symm
    _ = ∑ j ∈ Finset.range r, (2 * Real.cos ((2 * (j : ℝ) + 1) * β) * Real.sin β) := hsum.symm
    _ = ∑ j ∈ Finset.range r, 2 * Real.cos ((2 * (j : ℝ) + 1) * β) * Real.sin β := rfl

/-- Telescoping trigonometric identity: for $1 \le r$ and $\sin \beta \ne 0$,
$\sin(2 r \beta) \cot \beta = 1 + \cos(2 r \beta) + 2 \sum_{j=1}^{r-1} \cos(2 j \beta)$. -/
theorem sin_two_mul_mul_cot {r : ℕ} (hr : 1 ≤ r) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Real.sin (2 * (r : ℝ) * β) * Real.cot β =
      1 + Real.cos (2 * (r : ℝ) * β) +
        2 * ∑ j ∈ Finset.Ico 1 r, Real.cos (2 * (j : ℝ) * β) := by
  apply mul_right_cancel₀ hβ
  rw [Real.cot_eq_cos_div_sin, mul_assoc, div_mul_cancel₀ _ hβ]
  have hsplit :
      (1 + Real.cos (2 * (r : ℝ) * β) +
          2 * ∑ j ∈ Finset.Ico 1 r, Real.cos (2 * (j : ℝ) * β)) * Real.sin β =
        Real.sin β + Real.cos (2 * (r : ℝ) * β) * Real.sin β +
          ∑ j ∈ Finset.Ico 1 r, (2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β) := by
    rw [add_mul, add_mul, mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_assoc]
    ring_nf
  rw [hsplit]
  have hterm :
      ∀ j : ℕ,
        2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β =
          Real.sin ((2 * (j : ℝ) + 1) * β) - Real.sin ((2 * (j : ℝ) - 1) * β) := fun j ↦ by
    rw [Real.sin_sub_sin]
    have h1 : ((2 * (j : ℝ) + 1) * β - (2 * (j : ℝ) - 1) * β) / 2 = β := by ring
    have h2 : ((2 * (j : ℝ) + 1) * β + (2 * (j : ℝ) - 1) * β) / 2 = 2 * (j : ℝ) * β := by ring
    rw [h1, h2]
    ring
  have htele :
      ∑ j ∈ Finset.Ico 1 r, (2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β) =
        Real.sin ((2 * (r : ℝ) - 1) * β) - Real.sin β := by
    have hcongr :
        ∑ j ∈ Finset.Ico 1 r, (2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β) =
          ∑ j ∈ Finset.Ico 1 r,
            (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - 1) * β) - Real.sin ((2 * (j : ℝ) - 1) * β)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm j]
      push_cast
      ring_nf
    rw [hcongr, Finset.sum_Ico_sub (fun j : ℕ ↦ Real.sin ((2 * (j : ℝ) - 1) * β)) hr]
    simp only [Nat.cast_one]
    ring_nf
  rw [htele]
  have hlast :
      Real.sin (2 * (r : ℝ) * β) * Real.cos β =
        Real.cos (2 * (r : ℝ) * β) * Real.sin β + Real.sin ((2 * (r : ℝ) - 1) * β) := by
    have hang : (2 * (r : ℝ) - 1) * β = 2 * (r : ℝ) * β - β := by ring
    rw [hang, Real.sin_sub]
    ring
  linarith

/-- Telescoping trigonometric identity: for $\sin \beta \ne 0$,
$\sin((2 r + 1)\beta) (\sin \beta)^{-1} = 1 + 2 \sum_{j=1}^{r} \cos(2 j \beta)$. -/
theorem sin_two_mul_add_one_mul_sin_inv (r : ℕ) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Real.sin ((2 * (r : ℝ) + 1) * β) * (Real.sin β)⁻¹ =
      1 + 2 * ∑ j ∈ Finset.Ico 1 (r + 1), Real.cos (2 * (j : ℝ) * β) := by
  apply mul_right_cancel₀ hβ
  rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one]
  have hsplit :
      (1 + 2 * ∑ j ∈ Finset.Ico 1 (r + 1), Real.cos (2 * (j : ℝ) * β)) * Real.sin β =
        Real.sin β + ∑ j ∈ Finset.Ico 1 (r + 1), (2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β) := by
    rw [add_mul, one_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine congrArg (Real.sin β + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hsplit]
  have hterm :
      ∀ j : ℕ,
        2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β =
          Real.sin ((2 * (j : ℝ) + 1) * β) - Real.sin ((2 * (j : ℝ) - 1) * β) := fun j ↦ by
    rw [Real.sin_sub_sin]
    have h1 : ((2 * (j : ℝ) + 1) * β - (2 * (j : ℝ) - 1) * β) / 2 = β := by ring
    have h2 : ((2 * (j : ℝ) + 1) * β + (2 * (j : ℝ) - 1) * β) / 2 = 2 * (j : ℝ) * β := by ring
    rw [h1, h2]
    ring
  have hcongr :
      ∑ j ∈ Finset.Ico 1 (r + 1), (2 * Real.cos (2 * (j : ℝ) * β) * Real.sin β) =
        ∑ j ∈ Finset.Ico 1 (r + 1),
          (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) - 1) * β) - Real.sin ((2 * (j : ℝ) - 1) * β)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hterm j]
    push_cast
    ring_nf
  rw [hcongr, Finset.sum_Ico_sub (fun j : ℕ ↦ Real.sin ((2 * (j : ℝ) - 1) * β)) (by omega)]
  push_cast
  ring_nf

/-- Telescoping trigonometric identity: for $\sin \beta \ne 0$,
$\sin((2 r + 1)\beta) \cot \beta = \cos((2 r + 1)\beta) + 2 \sum_{j=0}^{r-1} \cos((2j + 1)\beta)$.
-/
theorem sin_two_mul_add_one_mul_cot (r : ℕ) {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Real.sin ((2 * (r : ℝ) + 1) * β) * Real.cot β =
      Real.cos ((2 * (r : ℝ) + 1) * β) +
        2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β) := by
  have h1 := sin_two_mul_mul_sin_inv r hβ
  have h_even_mul : Real.sin (2 * (r : ℝ) * β) =
      (2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β)) * Real.sin β := by
    calc
      Real.sin (2 * (r : ℝ) * β) =
          Real.sin (2 * (r : ℝ) * β) * ((Real.sin β)⁻¹ * Real.sin β) := by
        rw [inv_mul_cancel₀ hβ, mul_one]
      _ = (Real.sin (2 * (r : ℝ) * β) * (Real.sin β)⁻¹) * Real.sin β := by ring
      _ = (2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β)) * Real.sin β := by
        rw [h1]
  apply mul_right_cancel₀ hβ
  rw [Real.cot_eq_cos_div_sin, mul_assoc, div_mul_cancel₀ _ hβ]
  have hang : (2 * (r : ℝ) + 1) * β = 2 * (r : ℝ) * β + β := by ring
  rw [hang, Real.sin_add, Real.cos_add]
  have hsq : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  calc
    (Real.sin (2 * (r : ℝ) * β) * Real.cos β + Real.cos (2 * (r : ℝ) * β) * Real.sin β) *
        Real.cos β =
        Real.sin (2 * (r : ℝ) * β) * Real.cos β ^ 2 +
          Real.cos (2 * (r : ℝ) * β) * Real.cos β * Real.sin β := by ring
    _ = Real.sin (2 * (r : ℝ) * β) * (1 - Real.sin β ^ 2) +
          Real.cos (2 * (r : ℝ) * β) * Real.cos β * Real.sin β := by
        rw [show Real.cos β ^ 2 = 1 - Real.sin β ^ 2 by linarith]
    _ = Real.sin (2 * (r : ℝ) * β) - Real.sin (2 * (r : ℝ) * β) * Real.sin β * Real.sin β +
          Real.cos (2 * (r : ℝ) * β) * Real.cos β * Real.sin β := by ring
    _ = (2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β)) * Real.sin β -
          Real.sin (2 * (r : ℝ) * β) * Real.sin β * Real.sin β +
          Real.cos (2 * (r : ℝ) * β) * Real.cos β * Real.sin β := by
        rw [h_even_mul]
    _ = (Real.cos (2 * (r : ℝ) * β) * Real.cos β - Real.sin (2 * (r : ℝ) * β) * Real.sin β +
          2 * ∑ j ∈ Finset.range r, Real.cos ((2 * (j : ℝ) + 1) * β)) * Real.sin β := by ring

/-- Discrete cosine orthogonality over equispaced $m$-th roots of unity: for `1 ≤ m` and
`1 ≤ q < m`, $\sum_{k=0}^{m-1} \cos(\alpha - 2\pi q k / m) = 0$. -/
theorem sum_cos_sub_two_mul_pi_div {m q : ℕ} (hm : 1 ≤ m) (hq1 : 1 ≤ q) (hqm : q < m) (α : ℝ) :
    ∑ k : Fin m, Real.cos (α - 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ)) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let γ : ℝ := Real.pi * (q : ℝ) / (m : ℝ)
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    positivity
  have hγ_lt : γ < Real.pi := by
    dsimp [γ]
    rw [div_lt_iff₀ hm_pos]
    have hq_lt : (q : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hqm
    nlinarith [Real.pi_pos]
  have h2sin_ne : 2 * Real.sin γ ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_lt).ne'
  apply mul_left_cancel₀ h2sin_ne
  rw [mul_zero, Finset.mul_sum]
  have hterm :
      ∀ k : ℕ,
        2 * Real.sin γ * Real.cos (α - 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ)) =
          Real.sin (α - (2 * (k : ℝ) - 1) * γ) - Real.sin (α - (2 * ((k + 1 : ℕ) : ℝ) - 1) * γ) :=
    fun k ↦ by
      rw [Real.sin_sub_sin]
      have h1 :
          ((α - (2 * (k : ℝ) - 1) * γ) - (α - (2 * ((k + 1 : ℕ) : ℝ) - 1) * γ)) / 2 = γ := by
        push_cast; ring
      have h2 :
          ((α - (2 * (k : ℝ) - 1) * γ) + (α - (2 * ((k + 1 : ℕ) : ℝ) - 1) * γ)) / 2 =
            α - 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ) := by
        dsimp [γ]
        push_cast
        field_simp [hm_pos.ne']
        ring
      rw [h1, h2]
  have htele :
      ∑ k ∈ Finset.range m,
          (Real.sin (α - (2 * (k : ℝ) - 1) * γ) -
            Real.sin (α - (2 * ((k + 1 : ℕ) : ℝ) - 1) * γ)) =
        Real.sin (α + γ) - Real.sin (α - (2 * (m : ℝ) - 1) * γ) := by
    have hsub :=
      Finset.sum_range_sub' (fun k : ℕ ↦ Real.sin (α - (2 * (k : ℝ) - 1) * γ)) m
    simpa [Nat.cast_zero] using hsub
  have hcongr :
      ∑ k : Fin m, 2 * Real.sin γ * Real.cos (α - 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ)) =
        ∑ k ∈ Finset.range m,
          (Real.sin (α - (2 * (k : ℝ) - 1) * γ) -
            Real.sin (α - (2 * ((k + 1 : ℕ) : ℝ) - 1) * γ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      2 * Real.sin γ * Real.cos (α - 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ)))]
    exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hcongr, htele]
  have hper : α - (2 * (m : ℝ) - 1) * γ = (α + γ) - (q : ℤ) * (2 * Real.pi) := by
    dsimp [γ]
    push_cast
    field_simp [hm_pos.ne']
    ring
  rw [hper, Real.sin_sub_int_mul_two_pi, sub_self]

/-- Discrete cosine orthogonality with positive sign in the argument: for `1 ≤ m` and `1 ≤ q < m`,
$\sum_{k=0}^{m-1} \cos(\alpha + 2\pi q k / m) = 0$. -/
theorem sum_cos_add_two_mul_pi_div {m q : ℕ} (hm : 1 ≤ m) (hq1 : 1 ≤ q) (hqm : q < m) (α : ℝ) :
    ∑ k : Fin m, Real.cos (α + 2 * Real.pi * (q : ℝ) * (k : ℝ) / (m : ℝ)) = 0 := by
  have hneg := sum_cos_sub_two_mul_pi_div hm hq1 hqm (-α)
  refine Eq.trans ?_ hneg
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Real.cos_neg]
  congr 1
  ring

/-- Alternating sum over `Fin m` vanishes whenever `m` is even. -/
theorem sum_neg_one_pow_eq_zero_of_even {m : ℕ} (hm : Even m) :
    ∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) = 0 := by
  obtain ⟨r, rfl⟩ := hm
  rw [Fin.sum_univ_eq_sum_range]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + (r + 1) = (r + r) + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, zero_add, pow_succ, pow_add]
    simp

/-- Helper identity: `(-1)^k * (-1)^k = 1` in `ℝ`. -/
private lemma neg_one_pow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

/-- Exact denominator identity for even $m$: away from the nodes,
$\sin(m(\phi - \phi_0)) \sum_{k=0}^{m-1} (-1)^k \cot(\phi - \phi_k) = m$. -/
theorem sin_mul_sum_neg_one_pow_mul_cot_of_even {m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    (φ₀ : ℝ) {φ : ℝ} (hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0) :
    Real.sin ((m : ℝ) * (φ - φ₀)) *
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode m φ₀ k)) =
      (m : ℝ) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 1 ≤ r := by omega
  have hsin_eq :
      ∀ k : Fin (r + r),
        (-1 : ℝ) ^ (k : ℕ) * Real.sin ((r + r : ℕ) * (φ - equispacedNode (r + r) φ₀ k)) =
          Real.sin ((r + r : ℕ) * (φ - φ₀)) := fun k ↦ by
    have hm_ne : ((r + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hang :
        ((r + r : ℕ) : ℝ) * (φ - equispacedNode (r + r) φ₀ k) =
          ((r + r : ℕ) : ℝ) * (φ - φ₀) - (k : ℕ) * Real.pi := by
      rw [equispacedNode_def]
      field_simp
      ring
    rw [hang, Real.sin_sub_nat_mul_pi, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  rw [Finset.mul_sum]
  have hrewrite :
      ∑ k : Fin (r + r),
          Real.sin ((r + r : ℕ) * (φ - φ₀)) *
            ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode (r + r) φ₀ k)) =
        ∑ k : Fin (r + r),
          (1 + Real.cos (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) +
            2 * ∑ j ∈ Finset.Ico 1 r,
              Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htele := sin_two_mul_mul_cot hr (hφ k)
    have hm_real : ((r + r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hs1 : Real.sin ((r + r : ℕ) * (φ - φ₀)) =
        (-1 : ℝ) ^ (k : ℕ) * Real.sin (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) := by
      simpa only [hm_real] using (hsin_eq k).symm
    calc
      Real.sin ((r + r : ℕ) * (φ - φ₀)) *
          ((-1 : ℝ) ^ (k : ℕ) * Real.cot (φ - equispacedNode (r + r) φ₀ k))
        = ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) *
            (Real.sin (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) *
              Real.cot (φ - equispacedNode (r + r) φ₀ k)) := by
          rw [hs1]; ring
      _ = 1 + Real.cos (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) +
            2 * ∑ j ∈ Finset.Ico 1 r,
              Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) := by
          rw [neg_one_pow_mul_self, one_mul, htele]
  rw [hrewrite]
  simp_rw [Finset.sum_add_distrib]
  have hsum1 : ∑ _k : Fin (r + r), (1 : ℝ) = (r + r : ℕ) := by simp
  have hsum2 :
      ∑ k : Fin (r + r), Real.cos (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) = 0 := by
    have hm_ne : ((r + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcongr :
        ∑ k : Fin (r + r), Real.cos (2 * (r : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
          ∑ k : Fin (r + r),
            Real.cos (2 * (r : ℝ) * (φ - φ₀) -
              2 * Real.pi * (r : ℝ) * (k : ℝ) / ((r + r : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [equispacedNode_def]
      have hm_real : ((r + r : ℕ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
      rw [hm_real]
      field_simp
      ring
    rw [hcongr]
    exact sum_cos_sub_two_mul_pi_div hm hr (by omega) (2 * (r : ℝ) * (φ - φ₀))
  have hsum3 :
      ∑ k : Fin (r + r),
          2 * ∑ j ∈ Finset.Ico 1 r,
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have hm_ne : ((r + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcongr :
        ∑ k : Fin (r + r), Real.cos (2 * (j : ℝ) * (φ - equispacedNode (r + r) φ₀ k)) =
          ∑ k : Fin (r + r),
            Real.cos (2 * (j : ℝ) * (φ - φ₀) -
              2 * Real.pi * (j : ℝ) * (k : ℝ) / ((r + r : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [equispacedNode_def]
      field_simp
      ring
    rw [hcongr]
    exact sum_cos_sub_two_mul_pi_div hm hj.1 (by omega) (2 * (j : ℝ) * (φ - φ₀))
  rw [hsum1, hsum2, hsum3, add_zero, add_zero]

/-- Exact denominator identity for odd $m$: away from the nodes,
$\sin(m(\phi - \phi_0)) \sum_{k=0}^{m-1} (-1)^k (\sin(\phi - \phi_k))^{-1} = m$. -/
theorem sin_mul_sum_neg_one_pow_mul_sin_inv_of_odd {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m)
    (φ₀ : ℝ) {φ : ℝ} (hφ : ∀ k : Fin m, Real.sin (φ - equispacedNode m φ₀ k) ≠ 0) :
    Real.sin ((m : ℝ) * (φ - φ₀)) *
        (∑ k : Fin m, (-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode m φ₀ k))⁻¹) =
      (m : ℝ) := by
  obtain ⟨r, rfl⟩ := hodd
  have hsin_eq :
      ∀ k : Fin (2 * r + 1),
        (-1 : ℝ) ^ (k : ℕ) *
            Real.sin ((2 * r + 1 : ℕ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) =
          Real.sin ((2 * r + 1 : ℕ) * (φ - φ₀)) := fun k ↦ by
    have hm_ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hang :
        ((2 * r + 1 : ℕ) : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k) =
          ((2 * r + 1 : ℕ) : ℝ) * (φ - φ₀) - (k : ℕ) * Real.pi := by
      rw [equispacedNode_def]
      field_simp
      ring
    rw [hang, Real.sin_sub_nat_mul_pi, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  rw [Finset.mul_sum]
  have hrewrite :
      ∑ k : Fin (2 * r + 1),
          Real.sin ((2 * r + 1 : ℕ) * (φ - φ₀)) *
            ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode (2 * r + 1) φ₀ k))⁻¹) =
        ∑ k : Fin (2 * r + 1),
          (1 + 2 * ∑ j ∈ Finset.Ico 1 (r + 1),
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htele := sin_two_mul_add_one_mul_sin_inv r (hφ k)
    have hm_real : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
    have hs1 : Real.sin ((2 * r + 1 : ℕ) * (φ - φ₀)) =
        (-1 : ℝ) ^ (k : ℕ) *
          Real.sin ((2 * (r : ℝ) + 1) * (φ - equispacedNode (2 * r + 1) φ₀ k)) := by
      simpa only [hm_real] using (hsin_eq k).symm
    calc
      Real.sin ((2 * r + 1 : ℕ) * (φ - φ₀)) *
          ((-1 : ℝ) ^ (k : ℕ) * (Real.sin (φ - equispacedNode (2 * r + 1) φ₀ k))⁻¹)
        = ((-1 : ℝ) ^ (k : ℕ) * (-1 : ℝ) ^ (k : ℕ)) *
            (Real.sin ((2 * (r : ℝ) + 1) * (φ - equispacedNode (2 * r + 1) φ₀ k)) *
              (Real.sin (φ - equispacedNode (2 * r + 1) φ₀ k))⁻¹) := by
          rw [hs1]; ring
      _ = 1 + 2 * ∑ j ∈ Finset.Ico 1 (r + 1),
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) := by
          rw [neg_one_pow_mul_self, one_mul, htele]
  rw [hrewrite, Finset.sum_add_distrib]
  have hsum1 : ∑ _k : Fin (2 * r + 1), (1 : ℝ) = (2 * r + 1 : ℕ) := by simp
  have hsum2 :
      ∑ k : Fin (2 * r + 1),
          2 * ∑ j ∈ Finset.Ico 1 (r + 1),
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right 2 (Finset.sum_eq_zero fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have hm_ne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcongr :
        ∑ k : Fin (2 * r + 1),
            Real.cos (2 * (j : ℝ) * (φ - equispacedNode (2 * r + 1) φ₀ k)) =
          ∑ k : Fin (2 * r + 1),
            Real.cos (2 * (j : ℝ) * (φ - φ₀) -
              2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      rw [equispacedNode_def]
      field_simp
      ring
    rw [hcongr]
    exact sum_cos_sub_two_mul_pi_div hm hj.1 (by omega) (2 * (j : ℝ) * (φ - φ₀))
  rw [hsum1, hsum2, add_zero]

end TrigIdentities

end Trigonometric
