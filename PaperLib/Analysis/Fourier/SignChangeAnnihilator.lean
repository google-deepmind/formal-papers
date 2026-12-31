module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sign-Change Annihilator Trigonometric Polynomials

This module constructs real trigonometric polynomials that match the sign changes of any
continuous `2π`-periodic real function having at most `d` zeros in `[0, 2π]`.

## Main definitions

- `PaperLib.Fourier.signFactor`: the degree-`1` real trigonometric factor
  `cos ((β - α) / 2) - cos (θ - (α + β) / 2) = 2 sin ((θ - α) / 2) sin ((θ - β) / 2)`.
- `PaperLib.Fourier.signAnnihilator`: a signed product of `m` degree-`1` sign factors with leading
  sign `σ`.
- `PaperLib.Fourier.signAnnihilatorCoeffs`: the complex exponential Fourier coefficients of
  `PaperLib.Fourier.signAnnihilator`, defined recursively by discrete convolution.

## Main results

- `PaperLib.Fourier.signAnnihilator_eq_expSum`: exponential sum representation of
  `PaperLib.Fourier.signAnnihilator`.
- `PaperLib.Fourier.continuous_signAnnihilatorCoeffs`: continuity of the exponential coefficients
  in the sign-change nodes.
- `PaperLib.Fourier.norm_signAnnihilatorCoeffs_top` and
  `PaperLib.Fourier.norm_signAnnihilatorCoeffs_bot`: exact modulus `2 ^ (-m)` of the leading
  exponential coefficients when `|σ| = 1`.
- `PaperLib.Fourier.sum_norm_signAnnihilatorCoeffs_le`: `ℓ¹` coefficient bound `≤ 2 ^ m` when
  `|σ| = 1`.
- `PaperLib.Fourier.exists_signAnnihilator_mul_nonneg`: existence of a degree-`m` (`2 * m ≤ d`)
  sign-change annihilator trigonometric polynomial `P` with `0 ≤ P θ * f θ` for all `θ : ℝ`.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.Fourier

/-- The degree-`1` real trigonometric factor `cos ((β - α) / 2) - cos (θ - (α + β) / 2)`,
which changes sign at `θ ≡ α` and `θ ≡ β (mod 2π)`. -/
noncomputable def signFactor (α β θ : ℝ) : ℝ :=
  Real.cos ((β - α) / 2) - Real.cos (θ - (α + β) / 2)

/-- Unapplied definitional equation for `signFactor`. -/
theorem signFactor_def :
    signFactor = fun α β θ ↦ Real.cos ((β - α) / 2) - Real.cos (θ - (α + β) / 2) := by
  rfl

/-- Evaluation formula for `signFactor`. -/
@[simp]
theorem signFactor_apply (α β θ : ℝ) :
    signFactor α β θ = Real.cos ((β - α) / 2) - Real.cos (θ - (α + β) / 2) := by
  rfl

/-- Product-of-sines factorization of `signFactor`. -/
theorem signFactor_eq_two_mul_sin_mul_sin (α β θ : ℝ) :
    signFactor α β θ = 2 * Real.sin ((θ - α) / 2) * Real.sin ((θ - β) / 2) := by
  rw [signFactor_apply]
  have h1 : (β - α) / 2 = (θ - α) / 2 - (θ - β) / 2 := by ring
  have h2 : θ - (α + β) / 2 = (θ - α) / 2 + (θ - β) / 2 := by ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

/-- A degree-`m` real trigonometric polynomial built from a sign `σ` and `2 * m` sign-change
nodes `α : Fin (2 * m) → ℝ`. -/
noncomputable def signAnnihilator (σ : ℝ) (m : ℕ) (α : Fin (2 * m) → ℝ) (θ : ℝ) : ℝ :=
  σ * ∏ j : Fin m, signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ

/-- Unapplied definitional equation for `signAnnihilator`. -/
theorem signAnnihilator_def :
    signAnnihilator = fun σ m α θ ↦
      σ * ∏ j : Fin m, signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ := by
  rfl

/-- Evaluation formula for `signAnnihilator`. -/
@[simp]
theorem signAnnihilator_apply (σ : ℝ) (m : ℕ) (α : Fin (2 * m) → ℝ) (θ : ℝ) :
    signAnnihilator σ m α θ =
      σ * ∏ j : Fin m, signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ := by
  rfl

/-- Continuity of `signAnnihilator σ m α` as a function of the angle `θ`. -/
@[fun_prop]
theorem continuous_signAnnihilator (σ : ℝ) (m : ℕ) (α : Fin (2 * m) → ℝ) :
    Continuous (signAnnihilator σ m α) := by
  rw [signAnnihilator_def]
  refine continuous_const.mul ?_
  have hprod : ∀ s : Finset (Fin m),
      Continuous (fun θ ↦ ∏ j ∈ s,
        signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))
    | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        refine (continuous_const.sub
          (Real.continuous_cos.comp (continuous_id.sub continuous_const))).mul ih
  exact hprod Finset.univ

/-- Complex exponential Fourier coefficients of `signAnnihilator σ m α`, defined recursively
by discrete convolution with the degree-`1` factors. -/
noncomputable def signAnnihilatorCoeffs (σ : ℝ) : (m : ℕ) → (Fin (2 * m) → ℝ) → ℤ → ℂ
  | 0, _, j => if j = 0 then (σ : ℂ) else 0
  | m + 1, α, j =>
      let α' : Fin (2 * m) → ℝ := fun i ↦ α ⟨i.val, by omega⟩
      let a : ℝ := α ⟨2 * m, by omega⟩
      let b : ℝ := α ⟨2 * m + 1, by omega⟩
      let prev := signAnnihilatorCoeffs σ m α'
      (Real.cos ((b - a) / 2) : ℂ) * prev j
        - (Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j + 1)
        - (Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j - 1)

/-- Base case `m = 0` for `signAnnihilatorCoeffs`. -/
@[simp]
theorem signAnnihilatorCoeffs_zero (σ : ℝ) (α : Fin 0 → ℝ) (j : ℤ) :
    signAnnihilatorCoeffs σ 0 α j = if j = 0 then (σ : ℂ) else 0 := by
  rfl

/-- Recursive step `m + 1` for `signAnnihilatorCoeffs`. -/
theorem signAnnihilatorCoeffs_succ (σ : ℝ) (m : ℕ) (α : Fin (2 * (m + 1)) → ℝ) (j : ℤ) :
    signAnnihilatorCoeffs σ (m + 1) α j =
      (Real.cos ((α ⟨2 * m + 1, by omega⟩ - α ⟨2 * m, by omega⟩) / 2) : ℂ) *
          signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) j
        - (Complex.exp (((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2 : ℝ) *
            Complex.I) / 2) *
          signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) (j + 1)
        - (Complex.exp (-((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2 : ℝ) *
            Complex.I) / 2) *
          signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) (j - 1) := by
  rfl

-- The sign factors are real: each convolution pairs conjugate Laurent coefficients.
private lemma signAnnihilatorCoeffs_conj (σ : ℝ) (m : ℕ)
    (α : Fin (2 * m) → ℝ) (j : ℤ) :
    starRingEnd ℂ (signAnnihilatorCoeffs σ m α j) =
      signAnnihilatorCoeffs σ m α (-j) := by
  have hplus (x : ℝ) : starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I) / 2) =
      Complex.exp (-(x : ℂ) * Complex.I) / 2 := by
    rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofNat, mul_neg, neg_mul]
  have hminus (x : ℝ) : starRingEnd ℂ (Complex.exp (-(x : ℂ) * Complex.I) / 2) =
      Complex.exp ((x : ℂ) * Complex.I) / 2 := by
    simpa only [Complex.ofReal_neg, neg_neg] using hplus (-x)
  induction m generalizing j with
  | zero =>
      by_cases hj : j = 0
      · subst j; simp [signAnnihilatorCoeffs_zero]
      · have hj' : -j ≠ 0 := by omega
        simp [signAnnihilatorCoeffs_zero, hj, hj']
  | succ m ih =>
      rw [signAnnihilatorCoeffs_succ, signAnnihilatorCoeffs_succ]
      simp only [map_sub, map_mul, Complex.conj_ofReal, hplus, hminus, ih]
      rw [show -(j + 1) = -j - 1 by omega, show -(j - 1) = -j + 1 by omega]
      ring

/-- The exponential coefficients vanish for frequencies strictly below `-m`. -/
theorem signAnnihilatorCoeffs_eq_zero_of_lt {σ : ℝ} {m : ℕ} {α : Fin (2 * m) → ℝ} {j : ℤ}
    (hj : j < -(m : ℤ)) : signAnnihilatorCoeffs σ m α j = 0 := by
  induction m generalizing j with
  | zero =>
      rw [signAnnihilatorCoeffs_zero]
      have hne : j ≠ 0 := by omega
      simp [hne]
  | succ m ih =>
      rw [signAnnihilatorCoeffs_succ]
      have h0 : signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) j = 0 :=
        ih (by omega)
      have h1 : signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) (j + 1) = 0 :=
        ih (by omega)
      have h2 : signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) (j - 1) = 0 :=
        ih (by omega)
      simp [h0, h1, h2]

/-- The exponential coefficients vanish for frequencies strictly above `m`. -/
theorem signAnnihilatorCoeffs_eq_zero_of_gt {σ : ℝ} {m : ℕ} {α : Fin (2 * m) → ℝ} {j : ℤ}
    (hj : (m : ℤ) < j) : signAnnihilatorCoeffs σ m α j = 0 := by
  have hzero := signAnnihilatorCoeffs_eq_zero_of_lt (σ := σ) (α := α) (j := -j) (by omega)
  simpa only [hzero, map_zero, neg_neg] using (signAnnihilatorCoeffs_conj σ m α (-j)).symm

private lemma signFactor_complex_eq (a b θ : ℝ) :
    (signFactor a b θ : ℂ) =
      (Real.cos ((b - a) / 2) : ℂ)
        - (Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2) *
            Complex.exp ((-1 : ℂ) * θ * Complex.I)
        - (Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2) *
            Complex.exp ((1 : ℂ) * θ * Complex.I) := by
  rw [signFactor_apply, Complex.ofReal_sub]
  have hcos :
      (Real.cos (θ - (a + b) / 2) : ℂ) =
        (Complex.exp (((θ - (a + b) / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-(((θ - (a + b) / 2 : ℝ) : ℂ) * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  have he1 :
      Complex.exp (((θ - (a + b) / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) *
          Complex.exp ((1 : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he2 :
      Complex.exp (-(((θ - (a + b) / 2 : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((a + b) / 2 : ℝ) * Complex.I) *
          Complex.exp ((-1 : ℂ) * θ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcos, he1, he2]
  ring

private lemma signAnnihilator_succ (σ : ℝ) (m : ℕ) (α : Fin (2 * (m + 1)) → ℝ) (θ : ℝ) :
    signAnnihilator σ (m + 1) α θ =
      signAnnihilator σ m (fun i ↦ α ⟨i.val, by omega⟩) θ *
        signFactor (α ⟨2 * m, by omega⟩) (α ⟨2 * m + 1, by omega⟩) θ := by
  rw [signAnnihilator_apply, signAnnihilator_apply, Fin.prod_univ_castSucc, mul_assoc]
  rfl

private lemma sum_Icc_shift_zero {M : Type*} [AddCommMonoid M] {f : ℤ → M} {m : ℕ}
    (hlt : ∀ j, j < -(m : ℤ) → f j = 0) (hgt : ∀ j, (m : ℤ) < j → f j = 0) :
    ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), f j =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f j := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j _ hj
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj
    rcases hj with h | h
    · exact hlt j h
    · exact hgt j h

private lemma sum_Icc_shift_add_one {M : Type*} [AddCommMonoid M] {f : ℤ → M} {m : ℕ}
    (hlt : ∀ j, j < -(m : ℤ) → f j = 0) (hgt : ∀ j, (m : ℤ) < j → f j = 0) :
    ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), f (j + 1) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f j := by
  have hbij :
      ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), f (j + 1) =
        ∑ k ∈ Finset.Icc (-(m : ℤ)) (m + 2 : ℤ), f k := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      refine ⟨k - 1, ?_, by ring⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro j _
      rfl
  rw [hbij]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj₁ hj₂
    simp only [Finset.mem_Icc] at hj₁ hj₂
    by_cases hlt' : j < -(m : ℤ)
    · exact hlt j hlt'
    · exact hgt j (by omega)

private lemma sum_Icc_shift_sub_one {M : Type*} [AddCommMonoid M] {f : ℤ → M} {m : ℕ}
    (hlt : ∀ j, j < -(m : ℤ) → f j = 0) (hgt : ∀ j, (m : ℤ) < j → f j = 0) :
    ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), f (j - 1) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f j := by
  have hbij :
      ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), f (j - 1) =
        ∑ k ∈ Finset.Icc (-(m : ℤ) - 2) (m : ℤ), f k := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ _ j₂ _ h
      omega
    · intro k hk
      refine ⟨k + 1, ?_, by ring⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro j _
      rfl
  rw [hbij]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro j hj₁ hj₂
    simp only [Finset.mem_Icc] at hj₁ hj₂
    by_cases hlt' : j < -(m : ℤ)
    · exact hlt j hlt'
    · exact hgt j (by omega)

/-- Exponential sum representation of `signAnnihilator`. -/
theorem signAnnihilator_eq_expSum (σ : ℝ) (m : ℕ) (α : Fin (2 * m) → ℝ) (θ : ℝ) :
    (signAnnihilator σ m α θ : ℂ) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        signAnnihilatorCoeffs σ m α j * Complex.exp ((j : ℂ) * θ * Complex.I) := by
  induction m with
  | zero =>
      simp [signAnnihilator_apply]
  | succ m ih =>
      rw [signAnnihilator_succ, Complex.ofReal_mul, ih]
      set α' : Fin (2 * m) → ℝ := fun i ↦ α ⟨i.val, by omega⟩
      set a : ℝ := α ⟨2 * m, by omega⟩
      set b : ℝ := α ⟨2 * m + 1, by omega⟩
      set c0 : ℂ := (Real.cos ((b - a) / 2) : ℂ)
      set cm1 : ℂ := Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2
      set cp1 : ℂ := Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2
      set prev := signAnnihilatorCoeffs σ m α'
      have hsf : (signFactor a b θ : ℂ) =
          c0 - cm1 * Complex.exp ((-1 : ℂ) * θ * Complex.I)
            - cp1 * Complex.exp ((1 : ℂ) * θ * Complex.I) :=
        signFactor_complex_eq a b θ
      rw [hsf]
      have hterm :
          ∀ j : ℤ,
            signAnnihilatorCoeffs σ (m + 1) α j * Complex.exp ((j : ℂ) * θ * Complex.I) =
              c0 * (prev j * Complex.exp ((j : ℂ) * θ * Complex.I))
                - cm1 * Complex.exp ((-1 : ℂ) * θ * Complex.I) *
                    (prev (j + 1) * Complex.exp (((j + 1 : ℤ) : ℂ) * θ * Complex.I))
                - cp1 * Complex.exp ((1 : ℂ) * θ * Complex.I) *
                    (prev (j - 1) * Complex.exp (((j - 1 : ℤ) : ℂ) * θ * Complex.I)) := by
        intro j
        rw [signAnnihilatorCoeffs_succ]
        have he_add :
            Complex.exp ((-1 : ℂ) * θ * Complex.I) *
                Complex.exp (((j + 1 : ℤ) : ℂ) * θ * Complex.I) =
              Complex.exp ((j : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have he_sub :
            Complex.exp ((1 : ℂ) * θ * Complex.I) *
                Complex.exp (((j - 1 : ℤ) : ℂ) * θ * Complex.I) =
              Complex.exp ((j : ℂ) * θ * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          (c0 * prev j - cm1 * prev (j + 1) - cp1 * prev (j - 1)) *
              Complex.exp ((j : ℂ) * θ * Complex.I)
              = c0 * (prev j * Complex.exp ((j : ℂ) * θ * Complex.I))
                  - cm1 * prev (j + 1) * Complex.exp ((j : ℂ) * θ * Complex.I)
                  - cp1 * prev (j - 1) * Complex.exp ((j : ℂ) * θ * Complex.I) := by ring
          _ = c0 * (prev j * Complex.exp ((j : ℂ) * θ * Complex.I))
                - cm1 * prev (j + 1) *
                    (Complex.exp ((-1 : ℂ) * θ * Complex.I) *
                      Complex.exp (((j + 1 : ℤ) : ℂ) * θ * Complex.I))
                - cp1 * prev (j - 1) *
                    (Complex.exp ((1 : ℂ) * θ * Complex.I) *
                      Complex.exp (((j - 1 : ℤ) : ℂ) * θ * Complex.I)) := by
                rw [he_add, he_sub]
          _ = _ := by ring
      have hRHS :
          ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ),
              signAnnihilatorCoeffs σ (m + 1) α j * Complex.exp ((j : ℂ) * θ * Complex.I) =
            c0 * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
                prev j * Complex.exp ((j : ℂ) * θ * Complex.I)
              - cm1 * Complex.exp ((-1 : ℂ) * θ * Complex.I) *
                  ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
                    prev j * Complex.exp ((j : ℂ) * θ * Complex.I)
              - cp1 * Complex.exp ((1 : ℂ) * θ * Complex.I) *
                  ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
                    prev j * Complex.exp ((j : ℂ) * θ * Complex.I) := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hlt : ∀ j, j < -(m : ℤ) →
            prev j * Complex.exp ((j : ℂ) * θ * Complex.I) = 0 := fun j hj ↦ by
          dsimp only [prev]
          rw [signAnnihilatorCoeffs_eq_zero_of_lt hj, zero_mul]
        have hgt : ∀ j, (m : ℤ) < j →
            prev j * Complex.exp ((j : ℂ) * θ * Complex.I) = 0 := fun j hj ↦ by
          dsimp only [prev]
          rw [signAnnihilatorCoeffs_eq_zero_of_gt hj, zero_mul]
        rw [sum_Icc_shift_zero hlt hgt, sum_Icc_shift_add_one hlt hgt,
          sum_Icc_shift_sub_one hlt hgt]
      rw [hRHS]
      ring

/-- Continuity of each exponential coefficient in the sign-change node vector `α`. -/
theorem continuous_signAnnihilatorCoeffs (σ : ℝ) (m : ℕ) (j : ℤ) :
    Continuous (fun α : Fin (2 * m) → ℝ ↦ signAnnihilatorCoeffs σ m α j) := by
  induction m generalizing j with
  | zero =>
      simp only [signAnnihilatorCoeffs_zero]
      exact continuous_const
  | succ m ih =>
      simp only [signAnnihilatorCoeffs_succ]
      have hproj : Continuous (fun (α : Fin (2 * (m + 1)) → ℝ) ↦
          (fun i : Fin (2 * m) ↦ α ⟨i.val, by omega⟩)) :=
        continuous_pi fun i ↦ continuous_apply _
      have ha : Continuous (fun α : Fin (2 * (m + 1)) → ℝ ↦ α ⟨2 * m, by omega⟩) :=
        continuous_apply _
      have hb : Continuous (fun α : Fin (2 * (m + 1)) → ℝ ↦ α ⟨2 * m + 1, by omega⟩) :=
        continuous_apply _
      have hc0 : Continuous (fun α : Fin (2 * (m + 1)) → ℝ ↦
          (Real.cos ((α ⟨2 * m + 1, by omega⟩ - α ⟨2 * m, by omega⟩) / 2) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_cos.comp ((hb.sub ha).div_const 2))
      have hcm1 : Continuous (fun α : Fin (2 * (m + 1)) → ℝ ↦
          Complex.exp (((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2 : ℝ) *
            Complex.I) / 2) :=
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp ((ha.add hb).div_const 2)).mul
            continuous_const)).div_const 2
      have hcp1 : Continuous (fun α : Fin (2 * (m + 1)) → ℝ ↦
          Complex.exp (-((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2 : ℝ) *
            Complex.I) / 2) :=
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp ((ha.add hb).div_const 2)).neg).mul
            continuous_const)).div_const 2
      exact ((hc0.mul ((ih j).comp hproj)).sub (hcm1.mul ((ih (j + 1)).comp hproj))).sub
        (hcp1.mul ((ih (j - 1)).comp hproj))

private lemma norm_exp_real_mul_I_div_two (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) / 2‖ = (2 : ℝ)⁻¹ := by
  rw [norm_div, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- Exact modulus of the top leading exponential coefficient at frequency `m`. -/
theorem norm_signAnnihilatorCoeffs_top {σ : ℝ} (hσ : |σ| = 1) (m : ℕ) (α : Fin (2 * m) → ℝ) :
    ‖signAnnihilatorCoeffs σ m α (m : ℤ)‖ = (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero =>
      simp [signAnnihilatorCoeffs_zero, hσ]
  | succ m ih =>
      rw [signAnnihilatorCoeffs_succ]
      have h0 : signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) ((m + 1 : ℕ) : ℤ) = 0 :=
        signAnnihilatorCoeffs_eq_zero_of_gt (by omega)
      have h1 :
          signAnnihilatorCoeffs σ m (fun i ↦ α ⟨i.val, by omega⟩) (((m + 1 : ℕ) : ℤ) + 1) = 0 :=
        signAnnihilatorCoeffs_eq_zero_of_gt (by omega)
      have h2 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [h0, h1, h2]
      simp only [mul_zero, sub_zero, zero_sub, norm_neg, norm_mul]
      have hnorm :
          ‖Complex.exp (-((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2 : ℝ) *
            Complex.I) / 2‖ = (2 : ℝ)⁻¹ := by
        simpa [Complex.ofReal_neg] using
          norm_exp_real_mul_I_div_two (-((α ⟨2 * m, by omega⟩ + α ⟨2 * m + 1, by omega⟩) / 2))
      rw [hnorm, ih, pow_succ']

/-- Exact modulus of the bottom leading exponential coefficient at frequency `-m`. -/
theorem norm_signAnnihilatorCoeffs_bot {σ : ℝ} (hσ : |σ| = 1) (m : ℕ) (α : Fin (2 * m) → ℝ) :
    ‖signAnnihilatorCoeffs σ m α (-(m : ℤ))‖ = (2 : ℝ)⁻¹ ^ m := by
  rw [← signAnnihilatorCoeffs_conj σ m α (m : ℤ), Complex.norm_conj]
  exact norm_signAnnihilatorCoeffs_top hσ m α

/-- The `ℓ¹` norm of the exponential coefficients is bounded by `2 ^ m` when `|σ| = 1`. -/
theorem sum_norm_signAnnihilatorCoeffs_le {σ : ℝ} (hσ : |σ| = 1) (m : ℕ)
    (α : Fin (2 * m) → ℝ) :
    ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ‖signAnnihilatorCoeffs σ m α j‖ ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp [signAnnihilatorCoeffs_zero, hσ]
  | succ m ih =>
      set α' : Fin (2 * m) → ℝ := fun i ↦ α ⟨i.val, by omega⟩
      set a : ℝ := α ⟨2 * m, by omega⟩
      set b : ℝ := α ⟨2 * m + 1, by omega⟩
      set prev := signAnnihilatorCoeffs σ m α'
      have hterm :
          ∀ j : ℤ,
            ‖signAnnihilatorCoeffs σ (m + 1) α j‖ ≤
              ‖prev j‖ + (2 : ℝ)⁻¹ * ‖prev (j + 1)‖ + (2 : ℝ)⁻¹ * ‖prev (j - 1)‖ := by
        intro j
        rw [signAnnihilatorCoeffs_succ]
        have htri1 := norm_sub_le
          ((Real.cos ((b - a) / 2) : ℂ) * prev j -
            (Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j + 1))
          ((Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j - 1))
        have htri2 := norm_sub_le
          ((Real.cos ((b - a) / 2) : ℂ) * prev j)
          ((Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j + 1))
        have hcos : ‖(Real.cos ((b - a) / 2) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        have hcm1 : ‖Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2‖ = (2 : ℝ)⁻¹ :=
          norm_exp_real_mul_I_div_two _
        have hcp1 : ‖Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2‖ = (2 : ℝ)⁻¹ := by
          simpa [Complex.ofReal_neg] using norm_exp_real_mul_I_div_two (-((a + b) / 2))
        have hmul0 : ‖(Real.cos ((b - a) / 2) : ℂ) * prev j‖ ≤ ‖prev j‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) hcos
        have hmul1 :
            ‖(Complex.exp (((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j + 1)‖ =
              (2 : ℝ)⁻¹ * ‖prev (j + 1)‖ := by
          rw [norm_mul, hcm1]
        have hmul2 :
            ‖(Complex.exp (-((a + b) / 2 : ℝ) * Complex.I) / 2) * prev (j - 1)‖ =
              (2 : ℝ)⁻¹ * ‖prev (j - 1)‖ := by
          rw [norm_mul, hcp1]
        linarith
      have hlt : ∀ j, j < -(m : ℤ) → ‖prev j‖ = 0 := fun j hj ↦ by
        dsimp only [prev]
        rw [signAnnihilatorCoeffs_eq_zero_of_lt hj, norm_zero]
      have hgt : ∀ j, (m : ℤ) < j → ‖prev j‖ = 0 := fun j hj ↦ by
        dsimp only [prev]
        rw [signAnnihilatorCoeffs_eq_zero_of_gt hj, norm_zero]
      calc
        ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ),
            ‖signAnnihilatorCoeffs σ (m + 1) α j‖
            ≤ ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ),
                (‖prev j‖ + (2 : ℝ)⁻¹ * ‖prev (j + 1)‖ + (2 : ℝ)⁻¹ * ‖prev (j - 1)‖) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), ‖prev j‖)
              + (2 : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), ‖prev (j + 1)‖
              + (2 : ℝ)⁻¹ * ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), ‖prev (j - 1)‖ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * ∑ j ∈ Finset.Icc (-(m : ℤ)) m, ‖prev j‖ := by
              rw [sum_Icc_shift_zero hlt hgt, sum_Icc_shift_add_one hlt hgt,
                sum_Icc_shift_sub_one hlt hgt]
              ring
        _ ≤ 2 * (2 : ℝ) ^ m := by
              have hih := ih α'
              linarith
        _ = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']

private lemma signFactor_periodic (α β : ℝ) :
    Function.Periodic (signFactor α β) (2 * Real.pi) := by
  intro θ
  simp only [signFactor_apply]
  have h : θ + 2 * Real.pi - (α + β) / 2 = θ - (α + β) / 2 + 2 * Real.pi := by ring
  rw [h, Real.cos_add_two_pi]

private lemma signAnnihilator_periodic (σ : ℝ) (m : ℕ) (α : Fin (2 * m) → ℝ) :
    Function.Periodic (signAnnihilator σ m α) (2 * Real.pi) := by
  intro θ
  simp only [signAnnihilator_apply]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ signFactor_periodic _ _ θ

private lemma signFactor_pos_of_lt {θ₀ α β θ : ℝ}
    (hθ₀ : θ₀ ≤ θ) (hθ : θ < θ₀ + 2 * Real.pi)
    (hα : θ₀ < α) (hαβ : α < β) (hβ : β < θ₀ + 2 * Real.pi)
    (h : θ < α ∨ β < θ) : 0 < signFactor α β θ := by
  rw [signFactor_eq_two_mul_sin_mul_sin]
  rcases h with hlt | hgt
  · have h1 : Real.sin ((θ - α) / 2) < 0 := by
      have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < (α - θ) / 2 by linarith) (by linarith)
      rw [show (θ - α) / 2 = -((α - θ) / 2) by ring, Real.sin_neg]
      linarith
    have h2 : Real.sin ((θ - β) / 2) < 0 := by
      have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < (β - θ) / 2 by linarith) (by linarith)
      rw [show (θ - β) / 2 = -((β - θ) / 2) by ring, Real.sin_neg]
      linarith
    nlinarith
  · have h1 : 0 < Real.sin ((θ - α) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h2 : 0 < Real.sin ((θ - β) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity

private lemma signFactor_neg_of_between {θ₀ α β θ : ℝ}
    (hα : θ₀ < α) (hβ : β < θ₀ + 2 * Real.pi)
    (h1 : α < θ) (h2 : θ < β) : signFactor α β θ < 0 := by
  rw [signFactor_eq_two_mul_sin_mul_sin]
  have hs1 : 0 < Real.sin ((θ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : Real.sin ((θ - β) / 2) < 0 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi (show 0 < (β - θ) / 2 by linarith) (by linarith)
    rw [show (θ - β) / 2 = -((β - θ) / 2) by ring, Real.sin_neg]
    linarith
  nlinarith

private lemma same_sign_on_Ioo {f : ℝ → ℝ} (hf : Continuous f) {a b x y : ℝ}
    (hno : ∀ t ∈ Set.Ioo a b, f t ≠ 0) (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) :
    0 < f x * f y := by
  have hfx : f x ≠ 0 := hno x hx
  have hfy : f y ≠ 0 := hno y hy
  by_contra hle
  push Not at hle
  have hneg : f x * f y < 0 := lt_of_le_of_ne hle (mul_ne_zero hfx hfy)
  rcases le_total x y with hxy | hyx
  · have hsub : Set.Icc x y ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩
    rcases lt_or_gt_of_ne hfx with hfx_neg | hfx_pos
    · have hfy_pos : 0 < f y := by nlinarith
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc hxy hf.continuousOn ⟨hfx_neg.le, hfy_pos.le⟩
      exact hno c (hsub hc_mem) hfc
    · have hfy_neg : f y < 0 := by nlinarith
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc' hxy hf.continuousOn ⟨hfy_neg.le, hfx_pos.le⟩
      exact hno c (hsub hc_mem) hfc
  · have hsub : Set.Icc y x ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le hy.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    rcases lt_or_gt_of_ne hfy with hfy_neg | hfy_pos
    · have hfx_pos : 0 < f x := by nlinarith
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc hyx hf.continuousOn ⟨hfy_neg.le, hfx_pos.le⟩
      exact hno c (hsub hc_mem) hfc
    · have hfx_neg : f x < 0 := by nlinarith
      obtain ⟨c, hc_mem, hfc⟩ :=
        intermediate_value_Icc' hyx hf.continuousOn ⟨hfx_neg.le, hfy_pos.le⟩
      exact hno c (hsub hc_mem) hfc

private lemma boundary_sign_pos_right {f : ℝ → ℝ} (hf : Continuous f) {a b σ c : ℝ}
    (hab : a < b) (hfa : f a = c) (hc : c ≠ 0)
    (hsign : ∀ t ∈ Set.Ioo a b, 0 < σ * f t) : 0 < σ * c := by
  have hcont : ContinuousAt (fun t ↦ c * f t) a := continuousAt_const.mul hf.continuousAt
  have hpos0 : 0 < c * f a := by rw [hfa]; exact mul_self_pos.mpr hc
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos0))
  have hm_pos : 0 < min (b - a) δ := lt_min (sub_pos.mpr hab) hδ_pos
  have hm_le_ba : min (b - a) δ ≤ b - a := min_le_left _ _
  have hm_le_δ : min (b - a) δ ≤ δ := min_le_right _ _
  let t : ℝ := a + min (b - a) δ / 2
  have ht_Ioo : t ∈ Set.Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht_ball : t ∈ Metric.ball a δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t - a = min (b - a) δ / 2 by dsimp [t]; ring,
      abs_of_pos (by linarith)]
    linarith
  have h1 : 0 < c * f t := hδ ht_ball
  have h2 : 0 < σ * f t := hsign t ht_Ioo
  have hft_ne : f t ≠ 0 := fun h ↦ by simp [h] at h1
  have hsq : 0 < f t * f t := mul_self_pos.mpr hft_ne
  have hprod : 0 < (σ * c) * (f t * f t) := by
    rw [show (σ * c) * (f t * f t) = (σ * f t) * (c * f t) by ring]
    exact mul_pos h2 h1
  nlinarith

private lemma boundary_sign_pos_left {f : ℝ → ℝ} (hf : Continuous f) {a b σ c : ℝ}
    (hab : a < b) (hfb : f b = c) (hc : c ≠ 0)
    (hsign : ∀ t ∈ Set.Ioo a b, 0 < σ * f t) : 0 < σ * c := by
  have hcont : ContinuousAt (fun t ↦ c * f t) b := continuousAt_const.mul hf.continuousAt
  have hpos0 : 0 < c * f b := by rw [hfb]; exact mul_self_pos.mpr hc
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds (Ioi_mem_nhds hpos0))
  have hm_pos : 0 < min (b - a) δ := lt_min (sub_pos.mpr hab) hδ_pos
  have hm_le_ba : min (b - a) δ ≤ b - a := min_le_left _ _
  have hm_le_δ : min (b - a) δ ≤ δ := min_le_right _ _
  let t : ℝ := b - min (b - a) δ / 2
  have ht_Ioo : t ∈ Set.Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have ht_ball : t ∈ Metric.ball b δ := by
    rw [Metric.mem_ball, Real.dist_eq, show t - b = -(min (b - a) δ / 2) by dsimp [t]; ring,
      abs_neg, abs_of_pos (by linarith)]
    linarith
  have h1 : 0 < c * f t := hδ ht_ball
  have h2 : 0 < σ * f t := hsign t ht_Ioo
  have hft_ne : f t ≠ 0 := fun h ↦ by simp [h] at h1
  have hsq : 0 < f t * f t := mul_self_pos.mpr hft_ne
  have hprod : 0 < (σ * c) * (f t * f t) := by
    rw [show (σ * c) * (f t * f t) = (σ * f t) * (c * f t) by ring]
    exact mul_pos h2 h1
  nlinarith

private lemma exists_mem_Ioo_partition {z : ℕ → ℝ} {s : ℕ}
    (hz : ∀ i ≤ s, z i < z (i + 1)) {θ : ℝ}
    (hlo : z 0 < θ) (hhi : θ < z (s + 1)) (hne : ∀ i, 1 ≤ i → i ≤ s → θ ≠ z i) :
    ∃ k ≤ s, z k < θ ∧ θ < z (k + 1) := by
  induction s with
  | zero =>
      exact ⟨0, le_rfl, hlo, hhi⟩
  | succ s ih =>
      by_cases hlt : θ < z (s + 1)
      · obtain ⟨k, hk, h1, h2⟩ := ih (fun i hi ↦ hz i (by omega)) hlt
          (fun i hi1 hi2 ↦ hne i hi1 (by omega))
        exact ⟨k, by omega, h1, h2⟩
      · have hgt : z (s + 1) < θ :=
          lt_of_le_of_ne (not_lt.mp hlt) (hne (s + 1) (by omega) le_rfl).symm
        exact ⟨s + 1, le_rfl, hgt, hhi⟩

private lemma exists_mem_Ico_shift (θ₀ θ : ℝ) :
    ∃ (k : ℤ), θ - k * (2 * Real.pi) ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨⌊(θ - θ₀) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h2 := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ - θ₀) / (2 * Real.pi)))
    linarith
  · have h2 := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ - θ₀) / (2 * Real.pi)))
    linarith

private lemma fin_pred_iff_lt_card {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ r₁ r₂ : Fin n, r₁ ≤ r₂ → P r₂ → P r₁) (r : Fin n) :
    P r ↔ r.val < (Finset.univ.filter P).card := by
  constructor
  · intro hr
    have hsub : (Finset.univ.filter fun r' : Fin n ↦ r'.val ≤ r.val) ⊆ Finset.univ.filter P := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      exact hdown r' r hr' hr
    have hle := Finset.card_le_card hsub
    have hinit : (Finset.univ.filter fun r' : Fin n ↦ r'.val ≤ r.val).card = r.val + 1 := by
      rw [← Finset.card_range (r.val + 1)]
      refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
      · intro r' hr'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
        exact Finset.mem_range.mpr (by omega)
      · intro r₁ _ r₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          rfl⟩
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter P ⊆ (Finset.univ.filter fun r' : Fin n ↦ r'.val < r.val) := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
      by_contra hge
      exact hnot (hdown r r' (not_lt.mp hge) hr')
    have hle := Finset.card_le_card hsub
    have hinit : (Finset.univ.filter fun r' : Fin n ↦ r'.val < r.val).card = r.val := by
      have hbij :
          (Finset.univ.filter fun r' : Fin n ↦ r'.val < r.val).card =
            (Finset.range r.val).card := by
        refine Finset.card_bij (fun r' _ ↦ r'.val) ?_ ?_ ?_
        · intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          exact Finset.mem_range.mpr hr'
        · intro r₁ _ r₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hk
      rw [hbij, Finset.card_range]
    omega

private lemma prod_sign_of_even_or_odd {θ₀ θ : ℝ} {m c : ℕ} {α : Fin (2 * m) → ℝ}
    (hc_le : c ≤ 2 * m)
    (hθ₀ : θ₀ ≤ θ) (hθ : θ < θ₀ + 2 * Real.pi)
    (hα_lo : ∀ r, θ₀ < α r) (hα_hi : ∀ r, α r < θ₀ + 2 * Real.pi)
    (hα_mono : StrictMono α)
    (hlt_iff : ∀ r : Fin (2 * m), α r < θ ↔ r.val < c)
    (hne : ∀ r : Fin (2 * m), θ ≠ α r) :
    0 < (-1 : ℝ) ^ c *
      ∏ j : Fin m, signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ := by
  rcases Nat.even_or_odd c with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [hq, ← two_mul, Even.neg_one_pow (even_two_mul q), one_mul]
    refine Finset.prod_pos fun j _ ↦ ?_
    refine signFactor_pos_of_lt hθ₀ hθ (hα_lo _) (hα_mono (by simp)) (hα_hi _) ?_
    by_cases hj : j.val < q
    · right
      exact (hlt_iff ⟨2 * j.val + 1, by omega⟩).mpr (by simp; omega)
    · left
      have hnot : ¬ (α ⟨2 * j.val, by omega⟩ < θ) := by
        rw [hlt_iff]
        simp
        omega
      exact lt_of_le_of_ne (not_lt.mp hnot) (hne ⟨2 * j.val, by omega⟩)
  · have hq_lt : q < m := by omega
    let j₀ : Fin m := ⟨q, hq_lt⟩
    rw [Odd.neg_one_pow ⟨q, hq⟩, neg_one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hj₀_neg :
        signFactor (α ⟨2 * j₀.val, by omega⟩) (α ⟨2 * j₀.val + 1, by omega⟩) θ < 0 := by
      refine signFactor_neg_of_between (hα_lo _) (hα_hi _) ?_ ?_
      · exact (hlt_iff ⟨2 * j₀.val, by omega⟩).mpr (by simp [j₀]; omega)
      · have hnot : ¬ (α ⟨2 * j₀.val + 1, by omega⟩ < θ) := by
          rw [hlt_iff]
          simp [j₀]
          omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (hne ⟨2 * j₀.val + 1, by omega⟩)
    have hrest_pos :
        0 < ∏ j ∈ Finset.univ.erase j₀,
          signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ := by
      refine Finset.prod_pos fun j hj ↦ ?_
      have hj_ne : j.val ≠ q := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      refine signFactor_pos_of_lt hθ₀ hθ (hα_lo _) (hα_mono (by simp)) (hα_hi _) ?_
      by_cases hlt : j.val < q
      · right
        exact (hlt_iff ⟨2 * j.val + 1, by omega⟩).mpr (by simp; omega)
      · left
        have hnot : ¬ (α ⟨2 * j.val, by omega⟩ < θ) := by
          rw [hlt_iff]
          simp
          omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (hne ⟨2 * j.val, by omega⟩)
    nlinarith

/-- Every continuous `2π`-periodic real function with at most `d` zeros in `[0, 2π]` admits a
degree-`m` (`2 * m ≤ d`) sign-change annihilator trigonometric polynomial whose product with `f`
is everywhere nonnegative. -/
theorem exists_signAnnihilator_mul_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {d : ℕ}
    (hroots : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f θ = 0}.encard ≤ d) :
    ∃ (m : ℕ) (σ : ℝ) (α : Fin (2 * m) → ℝ),
      2 * m ≤ d ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ i, α i ∈ Set.Icc (0 : ℝ) (4 * Real.pi)) ∧
      (∀ θ : ℝ, 0 ≤ signAnnihilator σ m α θ * f θ) := by
  classical
  -- Step 1: Pick a non-zero base point θ₀ ∈ [0, 2π).
  set Z₀ : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | f θ = 0}
  have hZ₀_fin : Z₀.Finite := Set.finite_of_encard_le_coe hroots
  have hIco_inf : (Set.Ico (0 : ℝ) (2 * Real.pi)).Infinite := Set.Ico_infinite (by positivity)
  obtain ⟨θ₀, hθ₀_Ico, hθ₀_notZ₀⟩ := (hIco_inf.sdiff hZ₀_fin).nonempty
  have hθ₀_ne : f θ₀ ≠ 0 := fun hfz ↦ hθ₀_notZ₀ ⟨⟨hθ₀_Ico.1, hθ₀_Ico.2.le⟩, hfz⟩
  -- Step 2: The zero set Z' in (θ₀, θ₀ + 2π) is finite of cardinality ≤ d.
  set Z' : Set ℝ := {θ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | f θ = 0}
  let φ : ℝ → ℝ := fun θ ↦ if θ < 2 * Real.pi then θ else θ - 2 * Real.pi
  have hφ_maps : Set.MapsTo φ Z' Z₀ := by
    intro θ hθ
    rcases hθ with ⟨⟨h1, h2⟩, hfz⟩
    dsimp only [φ]
    split_ifs with hlt
    · exact ⟨⟨le_trans hθ₀_Ico.1 h1.le, hlt.le⟩, hfz⟩
    · have hge : 2 * Real.pi ≤ θ := not_lt.mp hlt
      refine ⟨⟨by linarith, by linarith [hθ₀_Ico.2]⟩, ?_⟩
      have hper_sub : f (θ - 2 * Real.pi) = f θ := by
        simpa [sub_add_cancel] using (hf_per (θ - 2 * Real.pi)).symm
      rw [hper_sub, hfz]
  have hφ_inj : Set.InjOn φ Z' := by
    intro x hx y hy hxy
    dsimp only [φ] at hxy
    split_ifs at hxy with hxlt hylt hylt
    · exact hxy
    · linarith [hx.1.1, hy.1.2]
    · linarith [hy.1.1, hx.1.2]
    · linarith
  have hZ'_card_le : Z'.encard ≤ d := calc
    Z'.encard = (φ '' Z').encard := (hφ_inj.encard_image).symm
    _ ≤ Z₀.encard := Set.encard_le_encard hφ_maps.image_subset
    _ ≤ d := hroots
  have hZ'_fin : Z'.Finite := Set.finite_of_encard_le_coe hZ'_card_le
  set S : Finset ℝ := hZ'_fin.toFinset
  set s : ℕ := S.card
  have hs_le_d : s ≤ d := by
    have h1 : (S.card : ℕ∞) = Z'.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      simp [S]
    exact_mod_cast h1.symm ▸ hZ'_card_le
  -- Step 3: Sort S as z 1 < ... < z s with z 0 = θ₀ and z (s + 1) = θ₀ + 2π.
  let e : Fin s ≃o S := S.orderIsoOfFin rfl
  let z : ℕ → ℝ := fun i ↦
    if h0 : i = 0 then θ₀
    else if h : i ≤ s then (e ⟨i - 1, by omega⟩ : ℝ)
    else θ₀ + 2 * Real.pi
  have hz_zero : z 0 = θ₀ := rfl
  have hz_top : z (s + 1) = θ₀ + 2 * Real.pi := by
    simp only [z, Nat.succ_ne_zero, ↓reduceDIte, Nat.not_succ_le_self]
  have hz_mem : ∀ i, 1 ≤ i → i ≤ s → z i ∈ Z' := by
    intro i hi1 hi2
    have hi0 : i ≠ 0 := by omega
    simp only [z, hi0, hi2, ↓reduceDIte]
    exact hZ'_fin.mem_toFinset.mp (e ⟨i - 1, by omega⟩).property
  have hz_step : ∀ i ≤ s, z i < z (i + 1) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      rw [hz_zero]
      by_cases hs0 : s = 0
      · rw [show (0 + 1 : ℕ) = s + 1 by omega, hz_top]
        linarith [Real.pi_pos]
      · exact (hz_mem 1 (by omega) (by omega)).1.1
    · by_cases his : i = s
      · rw [his, hz_top]
        exact (hz_mem s (by omega) le_rfl).1.2
      · have h1 : z i = (e ⟨i - 1, by omega⟩ : ℝ) := by
          simp only [z, hi0, hi, ↓reduceDIte]
        have h2 : z (i + 1) = (e ⟨i, by omega⟩ : ℝ) := by
          have hne' : i + 1 ≠ 0 := by omega
          have hle' : i + 1 ≤ s := by omega
          simp only [z, hne', hle', ↓reduceDIte]
          congr 2
        rw [h1, h2]
        exact e.strictMono (by simp [Fin.lt_def]; omega)
  have hz_strict : ∀ i j, i < j → j ≤ s + 1 → z i < z j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
        by_cases h : i = j
        · subst h
          exact hz_step i (by omega)
        · exact lt_trans (ih (by omega) (by omega)) (hz_step j (by omega))
  have hz_mono : ∀ i j, i ≤ j → j ≤ s + 1 → z i ≤ z j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hz_strict i j hlt hj).le
  have hno_zero : ∀ i ≤ s, ∀ θ ∈ Set.Ioo (z i) (z (i + 1)), f θ ≠ 0 := by
    intro i hi θ hθ hfz
    have hθ_in_Z' : θ ∈ Z' := by
      refine ⟨⟨lt_of_le_of_lt (hz_zero ▸ hz_mono 0 i (Nat.zero_le i) (by omega)) hθ.1,
        lt_of_lt_of_le hθ.2 (hz_top ▸ hz_mono (i + 1) (s + 1) (by omega) le_rfl)⟩, hfz⟩
    have hmemS : θ ∈ S := hZ'_fin.mem_toFinset.mpr hθ_in_Z'
    let idx := e.symm ⟨θ, hmemS⟩
    have hθ_eq : θ = z (idx.val + 1) := by
      have h1 : idx.val + 1 ≠ 0 := by omega
      have h2 : idx.val + 1 ≤ s := by omega
      simp only [z, h1, h2, ↓reduceDIte]
      have hval : (⟨idx.val + 1 - 1, by omega⟩ : Fin s) = idx := by ext; simp
      rw [hval]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨θ, hmemS⟩)).symm
    by_cases hle : idx.val + 1 ≤ i
    · linarith [hz_mono (idx.val + 1) i hle (by omega), hθ.1]
    · linarith [hz_mono (i + 1) (idx.val + 1) (by omega) (by omega), hθ.2]
  -- Step 4: Constant strict sign σ_seq i ∈ {1, -1} on each open interval (z i, z (i + 1)).
  let σ_seq : ℕ → ℝ := fun i ↦ if 0 < f ((z i + z (i + 1)) / 2) then 1 else -1
  have hσ_pm : ∀ i, σ_seq i = 1 ∨ σ_seq i = -1 := fun i ↦ by
    dsimp only [σ_seq]
    split_ifs <;> simp
  have hσ_pos : ∀ i ≤ s, ∀ θ ∈ Set.Ioo (z i) (z (i + 1)), 0 < σ_seq i * f θ := by
    intro i hi θ hθ
    have hmid_mem : (z i + z (i + 1)) / 2 ∈ Set.Ioo (z i) (z (i + 1)) :=
      ⟨by linarith [hz_step i hi], by linarith [hz_step i hi]⟩
    have hsame := same_sign_on_Ioo hf_cont (hno_zero i hi) hmid_mem hθ
    have hmid_ne : f ((z i + z (i + 1)) / 2) ≠ 0 := hno_zero i hi _ hmid_mem
    dsimp only [σ_seq]
    split_ifs with hp
    · nlinarith
    · have hn : f ((z i + z (i + 1)) / 2) < 0 := lt_of_le_of_ne (not_lt.mp hp) hmid_ne
      nlinarith
  -- Step 5: Match boundary signs at θ₀ = z 0 and θ₀ + 2π = z (s + 1).
  have hσ0_f0 : 0 < σ_seq 0 * f θ₀ :=
    boundary_sign_pos_right hf_cont (hz_step 0 (Nat.zero_le s)) (by rw [hz_zero]) hθ₀_ne
      (hσ_pos 0 (Nat.zero_le s))
  have hσs_f0 : 0 < σ_seq s * f θ₀ :=
    boundary_sign_pos_left hf_cont (hz_step s le_rfl) (by rw [hz_top, hf_per θ₀]) hθ₀_ne
      (hσ_pos s le_rfl)
  have hσ_eq : σ_seq 0 = σ_seq s := by
    rcases hσ_pm 0 with h0 | h0 <;> rcases hσ_pm s with hs | hs
    · rw [h0, hs]
    · rw [h0] at hσ0_f0; rw [hs] at hσs_f0; linarith
    · rw [h0] at hσ0_f0; rw [hs] at hσs_f0; linarith
    · rw [h0, hs]
  -- Step 6: Sign-change indices and parity.
  set I_sc : Finset ℕ := (Finset.Icc 1 s).filter (fun i ↦ σ_seq i ≠ σ_seq (i - 1))
  have hσ_formula : ∀ k ≤ s,
      σ_seq k = σ_seq 0 * (-1 : ℝ) ^ ((I_sc.filter (· ≤ k)).card) := by
    intro k hk
    induction k with
    | zero =>
        have hempty : I_sc.filter (· ≤ 0) = ∅ := by
          ext i
          simp [I_sc]
          omega
        rw [hempty, Finset.card_empty, pow_zero, mul_one]
    | succ k ih =>
        have hih := ih (by omega)
        by_cases hchg : σ_seq (k + 1) ≠ σ_seq k
        · have hmem : k + 1 ∈ I_sc := by
            simp only [I_sc, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, hk⟩, by simpa using hchg⟩
          have hfilt : I_sc.filter (· ≤ k + 1) = insert (k + 1) (I_sc.filter (· ≤ k)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hi, hle⟩
              rcases eq_or_lt_of_le hle with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hi, by omega⟩
            · rintro (rfl | ⟨hi, hle⟩)
              · exact ⟨hmem, le_rfl⟩
              · exact ⟨hi, by omega⟩
          have hnotmem : k + 1 ∉ I_sc.filter (· ≤ k) := by
            simp only [Finset.mem_filter, not_and]
            intro _
            omega
          rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ, ← mul_assoc, ← hih]
          rcases hσ_pm k with h1 | h1 <;> rcases hσ_pm (k + 1) with h2 | h2
          · exact absurd (h2.trans h1.symm) hchg
          · rw [h1, h2]; norm_num
          · rw [h1, h2]; norm_num
          · exact absurd (h2.trans h1.symm) hchg
        · push Not at hchg
          have hnotmem : k + 1 ∉ I_sc := by
            simp only [I_sc, Finset.mem_filter, Finset.mem_Icc, not_and]
            intro _
            simpa using hchg
          have hfilt : I_sc.filter (· ≤ k + 1) = I_sc.filter (· ≤ k) := by
            ext i
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hi, hle⟩
              refine ⟨hi, ?_⟩
              have hne : i ≠ k + 1 := fun heq ↦ hnotmem (heq ▸ hi)
              omega
            · rintro ⟨hi, hle⟩
              exact ⟨hi, by omega⟩
          rw [hfilt, ← hih, hchg]
  have hI_sc_even : Even I_sc.card := by
    have hfull : I_sc.filter (· ≤ s) = I_sc := by
      ext i
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hi
      exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have hpow : (-1 : ℝ) ^ I_sc.card = 1 := by
      have hform := hσ_formula s le_rfl
      rw [hfull, ← hσ_eq] at hform
      rcases hσ_pm 0 with h0 | h0 <;> rw [h0] at hform <;> linarith
    by_contra hnot
    have hodd : Odd I_sc.card := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_one_pow] at hpow
    linarith
  set m : ℕ := I_sc.card / 2
  have hm_card : I_sc.card = 2 * m := by
    rcases hI_sc_even with ⟨r, hr⟩
    omega
  have h2m_le_d : 2 * m ≤ d := by
    have hsub : I_sc.card ≤ (Finset.Icc 1 s).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hsub
    omega
  -- Step 7: Build the sorted sign-change node vector α : Fin (2 * m) → ℝ.
  let e_sc : Fin (2 * m) ≃o I_sc := I_sc.orderIsoOfFin hm_card
  let α : Fin (2 * m) → ℝ := fun r ↦ z (e_sc r : ℕ)
  have hα_idx : ∀ r : Fin (2 * m), 1 ≤ (e_sc r : ℕ) ∧ (e_sc r : ℕ) ≤ s := fun r ↦
    Finset.mem_Icc.mp (Finset.mem_filter.mp (e_sc r).property).1
  have hα_lo : ∀ r, θ₀ < α r := fun r ↦ (hz_mem _ (hα_idx r).1 (hα_idx r).2).1.1
  have hα_hi : ∀ r, α r < θ₀ + 2 * Real.pi := fun r ↦ (hz_mem _ (hα_idx r).1 (hα_idx r).2).1.2
  have hα_Icc : ∀ r, α r ∈ Set.Icc (0 : ℝ) (4 * Real.pi) := fun r ↦
    ⟨by linarith [hθ₀_Ico.1, hα_lo r], by linarith [hθ₀_Ico.2, hα_hi r]⟩
  have hα_mono : StrictMono α := fun r₁ r₂ hr ↦
    hz_strict _ _ (e_sc.strictMono hr) (by linarith [(hα_idx r₂).2])
  -- Step 8: Show 0 ≤ signAnnihilator (σ_seq 0) m α θ * f θ on [θ₀, θ₀ + 2π), then all ℝ.
  refine ⟨m, σ_seq 0, α, h2m_le_d, hσ_pm 0, hα_Icc, ?_⟩
  have h_on_Ico : ∀ θ ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi),
      0 ≤ signAnnihilator (σ_seq 0) m α θ * f θ := by
    intro θ hθ
    by_cases hfz : f θ = 0
    · simp [hfz]
    · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_gt
      · rw [signAnnihilator_apply]
        have hprod_pos :
            0 < ∏ j : Fin m,
              signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ₀ :=
          Finset.prod_pos fun j _ ↦
            signFactor_pos_of_lt le_rfl hθ.2 (hα_lo _) (hα_mono (by simp)) (hα_hi _)
              (Or.inl (hα_lo _))
        rw [show σ_seq 0 * (∏ j : Fin m,
              signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ₀) * f θ₀ =
            (∏ j : Fin m,
              signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ₀) *
              (σ_seq 0 * f θ₀) by ring]
        exact (mul_pos hprod_pos hσ0_f0).le
      · have hne_z : ∀ i, 1 ≤ i → i ≤ s → θ ≠ z i := fun i hi1 hi2 heq ↦
          hfz (heq ▸ (hz_mem i hi1 hi2).2)
        obtain ⟨k, hk_le, hzk_lt, hθ_lt⟩ :=
          exists_mem_Ioo_partition hz_step (by rw [hz_zero]; exact hθ_gt)
            (by rw [hz_top]; exact hθ.2) hne_z
        set c : ℕ := (I_sc.filter (· ≤ k)).card
        have hc_le : c ≤ 2 * m := by
          rw [← hm_card]
          exact Finset.card_filter_le _ _
        have hcard_eq : (Finset.univ.filter fun r : Fin (2 * m) ↦ (e_sc r : ℕ) ≤ k).card = c := by
          refine Finset.card_bij (fun r _ ↦ (e_sc r : ℕ)) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            exact Finset.mem_filter.mpr ⟨(e_sc r).property, hr⟩
          · intro r₁ _ r₂ _ heq
            exact e_sc.injective (Subtype.ext heq)
          · intro x hx
            simp only [Finset.mem_filter] at hx
            refine ⟨e_sc.symm ⟨x, hx.1⟩, ?_,
              congrArg Subtype.val (e_sc.apply_symm_apply ⟨x, hx.1⟩)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using hx.2
        have hlt_iff : ∀ r : Fin (2 * m), α r < θ ↔ r.val < c := by
          intro r
          have h1 : α r < θ ↔ (e_sc r : ℕ) ≤ k := by
            constructor
            · intro hlt
              by_contra hgt
              have hge : k + 1 ≤ (e_sc r : ℕ) := by omega
              linarith [hz_mono (k + 1) (e_sc r : ℕ) hge (by linarith [(hα_idx r).2])]
            · intro hle
              exact lt_of_le_of_lt (hz_mono (e_sc r : ℕ) k hle (by omega)) hzk_lt
          rw [h1, ← hcard_eq]
          exact fin_pred_iff_lt_card (fun r' : Fin (2 * m) ↦ (e_sc r' : ℕ) ≤ k)
            (fun r₁ r₂ hle h2 ↦ le_trans (e_sc.monotone hle) h2) r
        have hne_α : ∀ r : Fin (2 * m), θ ≠ α r := fun r ↦
          hne_z (e_sc r : ℕ) (hα_idx r).1 (hα_idx r).2
        have hprod_sign :=
          prod_sign_of_even_or_odd hc_le hθ.1 hθ.2 hα_lo hα_hi hα_mono hlt_iff hne_α
        have hf_sign : 0 < σ_seq k * f θ := hσ_pos k hk_le θ ⟨hzk_lt, hθ_lt⟩
        have hσk : σ_seq k = σ_seq 0 * (-1 : ℝ) ^ c := hσ_formula k hk_le
        rw [signAnnihilator_apply]
        have hsq : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
        have hrew :
            σ_seq 0 * (∏ j : Fin m,
                signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ) * f θ =
              ((-1 : ℝ) ^ c * ∏ j : Fin m,
                signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ) *
              (σ_seq k * f θ) := by
          rw [hσk]
          calc
            σ_seq 0 * (∏ j : Fin m,
                signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ) * f θ
                = ((-1 : ℝ) ^ c * (-1 : ℝ) ^ c) * (σ_seq 0 * (∏ j : Fin m,
                    signFactor (α ⟨2 * j.val, by omega⟩) (α ⟨2 * j.val + 1, by omega⟩) θ) *
                    f θ) := by rw [hsq, one_mul]
            _ = _ := by ring
        rw [hrew]
        exact (mul_pos hprod_sign hf_sign).le
  intro θ
  obtain ⟨k, hk⟩ := exists_mem_Ico_shift θ₀ θ
  have hper_prod : Function.Periodic (fun t ↦ signAnnihilator (σ_seq 0) m α t * f t)
      (2 * Real.pi) :=
    (signAnnihilator_periodic (σ_seq 0) m α).mul hf_per
  have heq :
      signAnnihilator (σ_seq 0) m α θ * f θ =
        signAnnihilator (σ_seq 0) m α (θ - k * (2 * Real.pi)) * f (θ - k * (2 * Real.pi)) := by
    have h := hper_prod.int_mul k (θ - k * (2 * Real.pi))
    simpa [sub_add_cancel] using h
  rw [heq]
  exact h_on_Ico _ hk

end PaperLib.Fourier

end
