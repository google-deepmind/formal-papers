module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.Ring

/-!
# Centro-Hermitian Matrices and Left-`Π`-Real Unitary Transforms

This module formalizes the exchange (anti-identity) matrix `Matrix.antiId`, the even- and
odd-dimensional left-`Π`-real unitary transform `Matrix.umpTransform` (`Q_μ`), centro-Hermitian
matrix extensions `Matrix.extendedMPMatrix`, and the real-valued similarity transform
`Matrix.realMPMatrix` (`G_re = Q_{μ₁}ᴴ * G_ex * Q_{2 μ₂}`).

## Main declarations

- `Matrix.antiId`: exchange (anti-identity) matrix `Υ_μ` of order `μ`, with involution,
  transpose, Hermitian, and index-reversal lemmas.
- `Matrix.umpTransform`: unitary left-`Π`-real matrix `Q_μ` for all `μ : ℕ`, with explicit
  even/odd characterizations (`Matrix.umpTransform_even`, `Matrix.umpTransform_odd`),
  left-`Π`-reality (`Matrix.antiId_mul_umpTransform`), and unitarity
  (`Matrix.umpTransform_conjTranspose_mul_self`, `Matrix.umpTransform_mul_conjTranspose_self`,
  `Matrix.umpTransform_mem_unitaryGroup`, `Matrix.isUnit_umpTransform`).
- `Matrix.extendedMPMatrix` and `Matrix.realMPMatrix`: centro-Hermitian extension
  `G_ex = [G : Υ_{μ₁} G^* Υ_{μ₂}]` and real-valued transform `G_re = Q_{μ₁}ᴴ G_ex Q_{2 μ₂}`
  (`Matrix.realMPMatrix_isReal`, `Matrix.realMPMatrix_im_eq_zero`).
- `Matrix.conj_realShuffle_isReal`: reality of `Q_μᴴ P Q_μ` for real centrosymmetric `P`.
- `Matrix.reMatrix` and `Matrix.imMatrix`: entrywise real and imaginary projections into `ℂ`.
- `Matrix.realMPMatrix_fin_two_witness`: concrete non-degenerate `2 × 4` real transform witness.

## References

* Weidong Li, Haifan Yin, Ziao Qin, Yandi Cao, Merouane Debbah, *A Multi-Dimensional Matrix
  Pencil-Based Channel Prediction Method for Massive MIMO with Mobility*, arXiv:2208.01935
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix

/-! ### Exchange Matrix `Υ_μ` -/

/-- Exchange (anti-identity) matrix `Υ_μ` of order `μ`, with ones on the anti-diagonal. -/
@[expose] def antiId (μ : ℕ) : Matrix (Fin μ) (Fin μ) ℂ :=
  fun i j ↦ if i = j.rev then 1 else 0

/-- Definitional expansion of `Matrix.antiId`. -/
theorem antiId_def (μ : ℕ) :
    antiId μ = fun (i j : Fin μ) ↦ if i = j.rev then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.antiId`. -/
@[simp, grind =]
theorem antiId_apply (μ : ℕ) (i j : Fin μ) :
    antiId μ i j = if i = j.rev then 1 else 0 :=
  rfl

/-- The exchange matrix is an involution: `Υ_μ * Υ_μ = 1`. -/
@[simp]
theorem antiId_mul_self (μ : ℕ) : antiId μ * antiId μ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ k : Fin μ, antiId μ i k * antiId μ k j = antiId μ i i.rev * antiId μ i.rev j := by
    refine Finset.sum_eq_single i.rev ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro k _ hk
    have hne : i ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [antiId_apply, hne]
  rw [hsum]
  simp [antiId_apply, Fin.rev_inj]

/-- The exchange matrix is symmetric: `Υ_μᵀ = Υ_μ`. -/
@[simp]
theorem antiId_transpose (μ : ℕ) : (antiId μ)ᵀ = antiId μ := by
  ext i j
  simp only [Matrix.transpose_apply, antiId_apply]
  by_cases h : j = i.rev
  · subst h; simp
  · have h' : i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp [h, h']

/-- The exchange matrix has real entries: `Υ_μ.map star = Υ_μ`. -/
theorem antiId_map_star (μ : ℕ) : (antiId μ).map star = antiId μ := by
  ext i j
  simp only [Matrix.map_apply, antiId_apply]
  split_ifs <;> simp

/-- The exchange matrix is Hermitian: `Υ_μᴴ = Υ_μ`. -/
@[simp]
theorem antiId_conjTranspose (μ : ℕ) : (antiId μ)ᴴ = antiId μ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, antiId_apply]
  by_cases h : j = i.rev
  · subst h; simp
  · have h' : i ≠ j.rev := fun heq ↦ h (by rw [heq, Fin.rev_rev])
    simp [h, h']

/-- Left-multiplication by `antiId` reverses the row index. -/
@[simp]
theorem antiId_mul_apply (μ : ℕ) {n : Type*} (A : Matrix (Fin μ) n ℂ) (i : Fin μ) (j : n) :
    (antiId μ * A) i j = A i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [antiId_apply]
  · intro k _ hk
    have hne : i ≠ k.rev := fun h ↦ hk (by rw [h, Fin.rev_rev])
    simp [antiId_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Right-multiplication by `antiId` reverses the column index. -/
@[simp]
theorem mul_antiId_apply {m : Type*} (μ : ℕ) (A : Matrix m (Fin μ) ℂ) (i : m) (j : Fin μ) :
    (A * antiId μ) i j = A i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [antiId_apply]
  · intro k _ hk
    simp [antiId_apply, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Two-sided multiplication by `antiId` reverses both row and column indices. -/
theorem antiId_mul_mul_antiId_apply (μ₁ μ₂ : ℕ) (A : Matrix (Fin μ₁) (Fin μ₂) ℂ)
    (i : Fin μ₁) (j : Fin μ₂) :
    (antiId μ₁ * A * antiId μ₂) i j = A i.rev j.rev := by
  rw [mul_antiId_apply, antiId_mul_apply]

/-! ### Unitary Left-`Π`-Real Transform `Q_μ` -/

/-- Unitary left-`Π`-real matrix `Q_μ` of order `μ` for both even and odd dimensions. -/
@[expose] noncomputable def umpTransform (μ : ℕ) : Matrix (Fin μ) (Fin μ) ℂ :=
  fun i j ↦
    if (j : ℕ) < μ / 2 then
      if (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    else if (μ + 1) / 2 ≤ (j : ℕ) then
      if (i : ℕ) = (j : ℕ) - (μ + 1) / 2 then
        Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if (i.rev : ℕ) = (j : ℕ) - (μ + 1) / 2 then
        -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
      else 0
    else
      if i = j then 1 else 0

/-- Definitional expansion of `Matrix.umpTransform`. -/
theorem umpTransform_def (μ : ℕ) :
    umpTransform μ = fun (i j : Fin μ) ↦
      if (j : ℕ) < μ / 2 then
        if (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
      else if (μ + 1) / 2 ≤ (j : ℕ) then
        if (i : ℕ) = (j : ℕ) - (μ + 1) / 2 then
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if (i.rev : ℕ) = (j : ℕ) - (μ + 1) / 2 then
          -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        else 0
      else
        if i = j then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.umpTransform`. -/
@[simp, grind =]
theorem umpTransform_apply (μ : ℕ) (i j : Fin μ) :
    umpTransform μ i j =
      if (j : ℕ) < μ / 2 then
        if (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
      else if (μ + 1) / 2 ≤ (j : ℕ) then
        if (i : ℕ) = (j : ℕ) - (μ + 1) / 2 then
          Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if (i.rev : ℕ) = (j : ℕ) - (μ + 1) / 2 then
          -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        else 0
      else
        if i = j then 1 else 0 :=
  rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma fin_rev_val_eq_add {μ : ℕ} (i : Fin μ) : (i.rev : ℕ) + (i : ℕ) + 1 = μ := by
  have h1 := i.isLt
  have h2 : (i.rev : ℕ) = μ - ((i : ℕ) + 1) := Fin.val_rev i
  omega

private lemma ne_rev_of_lt_half {μ : ℕ} {k : Fin μ} (hk : (k : ℕ) < μ / 2) : k ≠ k.rev := by
  intro h
  have hval : (k : ℕ) = (k.rev : ℕ) := congrArg Fin.val h
  have hsum := fin_rev_val_eq_add k
  omega

private lemma val_rev_ge_half_succ_of_lt_half {μ : ℕ} {k : Fin μ} (hk : (k : ℕ) < μ / 2) :
    (μ + 1) / 2 ≤ (k.rev : ℕ) := by
  have hsum := fin_rev_val_eq_add k
  omega

private lemma sum_two_terms {μ : ℕ} {a b : Fin μ} (hab : a ≠ b) (f : Fin μ → ℂ)
    (hzero : ∀ i : Fin μ, i ≠ a → i ≠ b → f i = 0) :
    ∑ i : Fin μ, f i = f a + f b := by
  have hpair : ∑ i ∈ ({a, b} : Finset (Fin μ)), f i = f a + f b := Finset.sum_pair hab
  rw [← hpair]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  exact hzero i hi.1 hi.2

/-- Explicit even-dimension formula for `umpTransform (2 * m)`: `Q_{2 m}` has no middle real
column and splits into `(1 / √2) [I_m, j I_m; Υ_m, -j Υ_m]`. -/
theorem umpTransform_even (m : ℕ) (i j : Fin (2 * m)) :
    umpTransform (2 * m) i j =
      if (j : ℕ) < m then
        if (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
      else
        if (i : ℕ) = (j : ℕ) - m then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if (i.rev : ℕ) = (j : ℕ) - m then -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        else 0 := by
  rw [umpTransform_apply]
  have h1 : (2 * m) / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  by_cases hj : (j : ℕ) < m
  · simp [hj]
  · have hjge : m ≤ (j : ℕ) := Nat.le_of_not_lt hj
    simp [hj, hjge]

/-- Explicit odd-dimension formula for `umpTransform (2 * m + 1)`: column `m` is the standard
basis vector `e_m`. -/
theorem umpTransform_odd (m : ℕ) (i j : Fin (2 * m + 1)) :
    umpTransform (2 * m + 1) i j =
      if (j : ℕ) < m then
        if (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
      else if (j : ℕ) = m then
        if (i : ℕ) = m then 1 else 0
      else
        if (i : ℕ) = (j : ℕ) - (m + 1) then Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        else if (i.rev : ℕ) = (j : ℕ) - (m + 1) then -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        else 0 := by
  rw [umpTransform_apply]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [h1, h2]
  by_cases hj1 : (j : ℕ) < m
  · simp [hj1]
  · by_cases hj2 : (j : ℕ) = m
    · simp [hj2, Fin.ext_iff]
    · have hjge : m + 1 ≤ (j : ℕ) := by omega
      simp only [hj1, hj2, hjge, ↓reduceIte]

/-- Left-`Π`-reality of the UMP transform: `Υ_μ * Q_μ = Q_μ.map star`. -/
theorem antiId_mul_umpTransform (μ : ℕ) :
    antiId μ * umpTransform μ = (umpTransform μ).map star := by
  ext i j
  rw [antiId_mul_apply, Matrix.map_apply, umpTransform_apply, umpTransform_apply]
  by_cases hj1 : (j : ℕ) < μ / 2
  · have hiff : ((i.rev : ℕ) = (j : ℕ) ∨ (i.rev.rev : ℕ) = (j : ℕ)) ↔
        ((i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ)) := by
      rw [Fin.rev_rev, or_comm]
    simp only [hj1, ↓reduceIte, hiff]
    split_ifs <;> simp
  · by_cases hj2 : (μ + 1) / 2 ≤ (j : ℕ)
    · have hklt : (j : ℕ) - (μ + 1) / 2 < μ / 2 := by
        have := j.isLt; omega
      have hdisj : ¬ ((i : ℕ) = (j : ℕ) - (μ + 1) / 2 ∧
          (i.rev : ℕ) = (j : ℕ) - (μ + 1) / 2) := by
        intro ⟨h1, h2⟩
        have hsum := fin_rev_val_eq_add i
        omega
      by_cases hi1 : (i : ℕ) = (j : ℕ) - (μ + 1) / 2
      · have hi2 : (i.rev : ℕ) ≠ (j : ℕ) - (μ + 1) / 2 := fun h ↦ hdisj ⟨hi1, h⟩
        simp only [hj1, hj2, hi1, hi2, Fin.rev_rev, ↓reduceIte]
        simp
      · by_cases hi2 : (i.rev : ℕ) = (j : ℕ) - (μ + 1) / 2
        · simp only [hj1, hj2, hi1, hi2, ↓reduceIte]
          simp
        · simp only [hj1, hj2, hi1, hi2, Fin.rev_rev, ↓reduceIte]
          simp
    · have hjrev : j.rev = j := by
        apply Fin.ext
        have hsum := fin_rev_val_eq_add j
        omega
      have hiff : i.rev = j ↔ i = j := by
        constructor <;> intro h
        · rw [← Fin.rev_rev i, h, hjrev]
        · rw [h, hjrev]
      simp only [hj1, hj2, ↓reduceIte, hiff]
      split_ifs <;> simp

/-- Conjugate transpose of `umpTransform` multiplied by `antiId` equals `(umpTransform μ)ᵀ`. -/
theorem conjTranspose_umpTransform_mul_antiId (μ : ℕ) :
    (umpTransform μ)ᴴ * antiId μ = (umpTransform μ)ᵀ := by
  have h := congrArg Matrix.conjTranspose (antiId_mul_umpTransform μ)
  rw [Matrix.conjTranspose_mul, antiId_conjTranspose] at h
  rw [h]
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]

/-- Columns of `umpTransform μ` are orthonormal: `Q_μᴴ * Q_μ = 1`. -/
theorem umpTransform_conjTranspose_mul_self (μ : ℕ) :
    (umpTransform μ)ᴴ * umpTransform μ = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj1_lt : (j₁ : ℕ) < μ / 2
  · have hne : j₁ ≠ j₁.rev := ne_rev_of_lt_half hj1_lt
    have hsum :
        ∑ i : Fin μ, (umpTransform μ)ᴴ j₁ i * umpTransform μ i j₂ =
          (umpTransform μ)ᴴ j₁ j₁ * umpTransform μ j₁ j₂ +
            (umpTransform μ)ᴴ j₁ j₁.rev * umpTransform μ j₁.rev j₂ := by
      refine sum_two_terms hne _ fun i hi1 hi2 ↦ ?_
      have h1 : (i : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hi1 (Fin.ext h)
      have h2 : (i.rev : ℕ) ≠ (j₁ : ℕ) := fun h ↦
        hi2 (by rw [← Fin.rev_rev i]; exact congrArg Fin.rev (Fin.ext h))
      simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, h1, h2, -Fin.val_rev]
    rw [hsum]
    have hQ1 : (umpTransform μ)ᴴ j₁ j₁ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt]
    have hQ2 : (umpTransform μ)ᴴ j₁ j₁.rev = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt]
    rw [hQ1, hQ2]
    by_cases hj2_lt : (j₂ : ℕ) < μ / 2
    · by_cases heq : j₁ = j₂
      · subst heq
        simp only [umpTransform_apply, hj1_lt, ↓reduceIte, or_true, true_or, Fin.rev_rev]
        rw [inv_sqrt_two_mul_self]
        norm_num
      · have h1 : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ heq (Fin.ext h)
        have h2 : (j₁.rev : ℕ) ≠ (j₂ : ℕ) := by
          have := val_rev_ge_half_succ_of_lt_half hj1_lt; omega
        simp [heq, umpTransform_apply, hj2_lt, h1, h2, -Fin.val_rev]
    · have hne12 : j₁ ≠ j₂ := fun h ↦ hj2_lt (h ▸ hj1_lt)
      simp only [hne12, ↓reduceIte]
      by_cases hj2_ge : (μ + 1) / 2 ≤ (j₂ : ℕ)
      · set k₂ := (j₂ : ℕ) - (μ + 1) / 2
        have hk2 : k₂ < μ / 2 := by have := j₂.isLt; omega
        have hrev_ne : (j₁.rev : ℕ) ≠ k₂ := by
          have := val_rev_ge_half_succ_of_lt_half hj1_lt; omega
        by_cases heqk : (j₁ : ℕ) = k₂
        · simp only [umpTransform_apply, hj2_lt, ↓reduceIte, hj2_ge, k₂, heqk, hrev_ne,
            Fin.rev_rev]
          ring
        · simp [umpTransform_apply, hj2_lt, hj2_ge, k₂, heqk, hrev_ne, -Fin.val_rev]
      · have hj2_rev : j₂.rev = j₂ := by
          apply Fin.ext; have := fin_rev_val_eq_add j₂; omega
        have h1 : j₁ ≠ j₂ := hne12
        have h2 : j₁.rev ≠ j₂ := fun h ↦ by
          have : j₁ = j₂ := by rw [← Fin.rev_rev j₁, h, hj2_rev]
          exact hne12 this
        simp [umpTransform_apply, hj2_lt, hj2_ge, h1, h2]
  · by_cases hj1_ge : (μ + 1) / 2 ≤ (j₁ : ℕ)
    · set k₁_val := (j₁ : ℕ) - (μ + 1) / 2
      have hk1_lt : k₁_val < μ / 2 := by have := j₁.isLt; omega
      have hk1_bound : k₁_val < μ := by omega
      let k₁ : Fin μ := ⟨k₁_val, hk1_bound⟩
      have hne : k₁ ≠ k₁.rev := ne_rev_of_lt_half hk1_lt
      have hrev_ne : (k₁.rev : ℕ) ≠ k₁_val := fun h ↦ hne (Fin.ext h).symm
      have hsum :
          ∑ i : Fin μ, (umpTransform μ)ᴴ j₁ i * umpTransform μ i j₂ =
            (umpTransform μ)ᴴ j₁ k₁ * umpTransform μ k₁ j₂ +
              (umpTransform μ)ᴴ j₁ k₁.rev * umpTransform μ k₁.rev j₂ := by
        refine sum_two_terms hne _ fun i hi1 hi2 ↦ ?_
        have h1 : (i : ℕ) ≠ k₁_val := fun h ↦ hi1 (Fin.ext h)
        have h2 : (i.rev : ℕ) ≠ k₁_val := fun h ↦
          hi2 (by rw [← Fin.rev_rev i]; exact congrArg Fin.rev (Fin.ext h))
        simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, hj1_ge, k₁_val, h1, h2,
          -Fin.val_rev]
      rw [hsum]
      have hQ1 : (umpTransform μ)ᴴ j₁ k₁ = -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
        simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, hj1_ge, k₁, k₁_val]
      have hQ2 : (umpTransform μ)ᴴ j₁ k₁.rev = Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, hj1_ge, k₁, k₁_val, hrev_ne,
          -Fin.val_rev]
      rw [hQ1, hQ2]
      by_cases hj2_lt : (j₂ : ℕ) < μ / 2
      · have hne12 : j₁ ≠ j₂ := fun h ↦ hj1_lt (h ▸ hj2_lt)
        simp only [hne12, ↓reduceIte]
        have hrev_ne2 : (k₁.rev : ℕ) ≠ (j₂ : ℕ) := by
          have := val_rev_ge_half_succ_of_lt_half (k := k₁) hk1_lt; omega
        by_cases heqk : (k₁ : ℕ) = (j₂ : ℕ)
        · simp only [umpTransform_apply, hj2_lt, ↓reduceIte, heqk, true_or, Fin.rev_rev, or_true]
          ring
        · simp [umpTransform_apply, hj2_lt, heqk, hrev_ne2, -Fin.val_rev]
      · by_cases hj2_ge : (μ + 1) / 2 ≤ (j₂ : ℕ)
        · set k₂_val := (j₂ : ℕ) - (μ + 1) / 2
          have hk2_lt : k₂_val < μ / 2 := by have := j₂.isLt; omega
          have hrev_ne2 : (k₁.rev : ℕ) ≠ k₂_val := by
            have := val_rev_ge_half_succ_of_lt_half (k := k₁) hk1_lt; omega
          by_cases heq : j₁ = j₂
          · subst heq
            simp only [umpTransform_apply, hj1_lt, ↓reduceIte, hj1_ge, k₁, k₁_val, hrev_ne,
              Fin.rev_rev]
            have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
            have hsq := inv_sqrt_two_mul_self
            calc
              -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
                    (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
                  Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    -(Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
                  = -2 * (Complex.I * Complex.I) *
                      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by ring
              _ = -2 * (-1) * (2 : ℂ)⁻¹ := by rw [hI, hsq]
              _ = 1 := by norm_num
          · have hk_ne : k₁_val ≠ k₂_val := fun h ↦ by
              apply heq; apply Fin.ext; omega
            simp only [heq, ↓reduceIte]
            simp [umpTransform_apply, hj2_lt, hj2_ge, k₁, k₁_val, k₂_val, hk_ne, hrev_ne2,
              -Fin.val_rev]
        · have hne12 : j₁ ≠ j₂ := fun h ↦ hj2_ge (h ▸ hj1_ge)
          simp only [hne12, ↓reduceIte]
          have h1 : k₁ ≠ j₂ := fun h ↦ by
            have hk1_eq : (k₁ : ℕ) = k₁_val := rfl
            have : (k₁ : ℕ) = (j₂ : ℕ) := congrArg Fin.val h; omega
          have h2 : k₁.rev ≠ j₂ := fun h ↦ by
            have := val_rev_ge_half_succ_of_lt_half (k := k₁) hk1_lt
            have : (k₁.rev : ℕ) = (j₂ : ℕ) := congrArg Fin.val h; omega
          simp [umpTransform_apply, hj2_lt, hj2_ge, h1, h2]
    · have hsum :
          ∑ i : Fin μ, (umpTransform μ)ᴴ j₁ i * umpTransform μ i j₂ =
            (umpTransform μ)ᴴ j₁ j₁ * umpTransform μ j₁ j₂ := by
        refine Finset.sum_eq_single j₁ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
        intro i _ hi
        simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, hj1_ge, hi]
      rw [hsum]
      have hQ1 : (umpTransform μ)ᴴ j₁ j₁ = 1 := by
        simp [Matrix.conjTranspose_apply, umpTransform_apply, hj1_lt, hj1_ge]
      rw [hQ1, one_mul]
      have hj1_rev : j₁.rev = j₁ := by
        apply Fin.ext; have := fin_rev_val_eq_add j₁; omega
      by_cases hj2_lt : (j₂ : ℕ) < μ / 2
      · have hne12 : j₁ ≠ j₂ := fun h ↦ hj1_lt (h ▸ hj2_lt)
        have hval : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h ↦ hne12 (Fin.ext h)
        simp [hne12, umpTransform_apply, hj2_lt, hj1_rev, hval]
      · by_cases hj2_ge : (μ + 1) / 2 ≤ (j₂ : ℕ)
        · have hne12 : j₁ ≠ j₂ := fun h ↦ hj1_ge (h ▸ hj2_ge)
          have hval : (j₁ : ℕ) ≠ (j₂ : ℕ) - (μ + 1) / 2 := by
            have := j₂.isLt; omega
          simp [hne12, umpTransform_apply, hj2_lt, hj2_ge, hj1_rev, hval]
        · have heq : j₁ = j₂ := by apply Fin.ext; omega
          subst heq
          simp [umpTransform_apply, hj1_lt, hj1_ge]

/-- Rows of `umpTransform μ` are orthonormal: `Q_μ * Q_μᴴ = 1`. -/
theorem umpTransform_mul_conjTranspose_self (μ : ℕ) :
    umpTransform μ * (umpTransform μ)ᴴ = 1 :=
  mul_eq_one_comm.mp (umpTransform_conjTranspose_mul_self μ)

/-- `umpTransform μ` belongs to the unitary group `Matrix.unitaryGroup (Fin μ) ℂ`. -/
theorem umpTransform_mem_unitaryGroup (μ : ℕ) :
    umpTransform μ ∈ Matrix.unitaryGroup (Fin μ) ℂ :=
  ⟨umpTransform_conjTranspose_mul_self μ, umpTransform_mul_conjTranspose_self μ⟩

/-- `umpTransform μ` is an invertible matrix. -/
theorem isUnit_umpTransform (μ : ℕ) : IsUnit (umpTransform μ) :=
  ⟨⟨umpTransform μ, (umpTransform μ)ᴴ,
      umpTransform_mul_conjTranspose_self μ, umpTransform_conjTranspose_mul_self μ⟩, rfl⟩

/-! ### Centro-Hermitian Real Transformation and Real/Imaginary Projections -/

private lemma matrix_map_star_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

private lemma matrix_conjTranspose_map_star {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ.map star = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]

/-- Entrywise conjugation identity for two-sided `umpTransform` conjugation:
`(Q_{μ₁}ᴴ * A * Q_{μ₂}).map star = Q_{μ₁}ᴴ * (Υ_{μ₁} * A.map star * Υ_{μ₂}) * Q_{μ₂}`. -/
theorem map_star_conjTranspose_umpTransform_mul_mul_umpTransform {μ₁ μ₂ : ℕ}
    (A : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    ((umpTransform μ₁)ᴴ * A * umpTransform μ₂).map star =
      (umpTransform μ₁)ᴴ * (antiId μ₁ * A.map star * antiId μ₂) * umpTransform μ₂ := by
  rw [matrix_map_star_mul, matrix_map_star_mul, matrix_conjTranspose_map_star,
    ← conjTranspose_umpTransform_mul_antiId, ← antiId_mul_umpTransform]
  simp only [Matrix.mul_assoc]

/-- Centro-Hermitian extended matrix `G_ex = [G : Υ_{μ₁} G^* Υ_{μ₂}]`. -/
@[expose] def extendedMPMatrix {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    Matrix (Fin μ₁) (Fin (2 * μ₂)) ℂ :=
  fun i j ↦
    if h : (j : ℕ) < μ₂ then
      G i ⟨(j : ℕ), h⟩
    else
      (antiId μ₁ * G.map star * antiId μ₂) i ⟨(j : ℕ) - μ₂, by omega⟩

/-- Definitional expansion of `Matrix.extendedMPMatrix`. -/
theorem extendedMPMatrix_def {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    extendedMPMatrix G = fun (i : Fin μ₁) (j : Fin (2 * μ₂)) ↦
      if h : (j : ℕ) < μ₂ then
        G i ⟨(j : ℕ), h⟩
      else
        (antiId μ₁ * G.map star * antiId μ₂) i ⟨(j : ℕ) - μ₂, by omega⟩ :=
  rfl

/-- Entrywise formula for `Matrix.extendedMPMatrix`. -/
@[simp, grind =]
theorem extendedMPMatrix_apply {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ)
    (i : Fin μ₁) (j : Fin (2 * μ₂)) :
    extendedMPMatrix G i j =
      if h : (j : ℕ) < μ₂ then
        G i ⟨(j : ℕ), h⟩
      else
        (antiId μ₁ * G.map star * antiId μ₂) i ⟨(j : ℕ) - μ₂, by omega⟩ :=
  rfl

/-- `extendedMPMatrix G` is centro-Hermitian: `Υ_{μ₁} * G_ex * Υ_{2 μ₂} = G_ex.map star`. -/
theorem antiId_mul_extendedMPMatrix_mul_antiId {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    antiId μ₁ * extendedMPMatrix G * antiId (2 * μ₂) = (extendedMPMatrix G).map star := by
  ext i j
  rw [antiId_mul_mul_antiId_apply, Matrix.map_apply, extendedMPMatrix_apply, extendedMPMatrix_apply]
  have hrev_sum := fin_rev_val_eq_add j
  by_cases hj : (j : ℕ) < μ₂
  · have hrev_ge : ¬ (j.rev : ℕ) < μ₂ := by omega
    simp only [hj, hrev_ge, ↓reduceDIte, antiId_mul_mul_antiId_apply, Matrix.map_apply, Fin.rev_rev]
    have hidx : (⟨(j.rev : ℕ) - μ₂, by omega⟩ : Fin μ₂).rev = ⟨(j : ℕ), hj⟩ := by
      apply Fin.ext
      have := fin_rev_val_eq_add (⟨(j.rev : ℕ) - μ₂, by omega⟩ : Fin μ₂)
      dsimp only at this ⊢
      omega
    rw [hidx]
  · have hrev_lt : (j.rev : ℕ) < μ₂ := by omega
    simp only [hj, hrev_lt, ↓reduceDIte, antiId_mul_mul_antiId_apply, Matrix.map_apply, star_star]
    have hidx : (⟨(j.rev : ℕ), hrev_lt⟩ : Fin μ₂) =
        (⟨(j : ℕ) - μ₂, by omega⟩ : Fin μ₂).rev := by
      apply Fin.ext
      have := fin_rev_val_eq_add (⟨(j : ℕ) - μ₂, by omega⟩ : Fin μ₂)
      dsimp only at this ⊢
      omega
    rw [hidx]

/-- Real-valued UMP transformed matrix `G_re = Q_{μ₁}ᴴ * G_ex * Q_{2 μ₂}`. -/
@[expose] noncomputable def realMPMatrix {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    Matrix (Fin μ₁) (Fin (2 * μ₂)) ℂ :=
  (umpTransform μ₁)ᴴ * extendedMPMatrix G * umpTransform (2 * μ₂)

/-- Definitional expansion of `Matrix.realMPMatrix`. -/
theorem realMPMatrix_def {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    realMPMatrix G = (umpTransform μ₁)ᴴ * extendedMPMatrix G * umpTransform (2 * μ₂) :=
  rfl

/-- `realMPMatrix G` is real-valued: `(realMPMatrix G).map star = realMPMatrix G`. -/
theorem realMPMatrix_isReal {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) :
    (realMPMatrix G).map star = realMPMatrix G := by
  rw [realMPMatrix_def, map_star_conjTranspose_umpTransform_mul_mul_umpTransform,
    ← antiId_mul_extendedMPMatrix_mul_antiId]
  simp only [Matrix.mul_assoc, antiId_mul_self, Matrix.mul_one]
  rw [← Matrix.mul_assoc (antiId μ₁), antiId_mul_self, Matrix.one_mul]

/-- Every entry of `realMPMatrix G` has zero imaginary part. -/
theorem realMPMatrix_im_eq_zero {μ₁ μ₂ : ℕ} (G : Matrix (Fin μ₁) (Fin μ₂) ℂ)
    (i : Fin μ₁) (j : Fin (2 * μ₂)) :
    (realMPMatrix G i j).im = 0 := by
  have h := congrFun (congrFun (realMPMatrix_isReal G) i) j
  rw [Matrix.map_apply] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Conjugating a real centrosymmetric matrix `P` (`P.map star = P` and `Υ_μ * P = P * Υ_μ`)
by `umpTransform μ` yields a real matrix `Q_μᴴ * P * Q_μ`. -/
theorem conj_realShuffle_isReal {μ : ℕ} (P : Matrix (Fin μ) (Fin μ) ℂ)
    (hreal : P.map star = P) (hcomm : antiId μ * P = P * antiId μ) :
    ((umpTransform μ)ᴴ * P * umpTransform μ).map star =
      (umpTransform μ)ᴴ * P * umpTransform μ := by
  rw [map_star_conjTranspose_umpTransform_mul_mul_umpTransform, hreal, hcomm,
    Matrix.mul_assoc P, antiId_mul_self, Matrix.mul_one]

/-- Entrywise real-part matrix embedded in `ℂ`. -/
@[expose] def reMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map fun z ↦ (z.re : ℂ)

/-- Definitional expansion of `Matrix.reMatrix`. -/
theorem reMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    reMatrix A = A.map fun z ↦ (z.re : ℂ) :=
  rfl

/-- Entrywise formula for `Matrix.reMatrix`. -/
@[simp, grind =]
theorem reMatrix_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    reMatrix A i j = ((A i j).re : ℂ) :=
  rfl

/-- Entrywise imaginary-part matrix embedded in `ℂ`. -/
@[expose] def imMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map fun z ↦ (z.im : ℂ)

/-- Definitional expansion of `Matrix.imMatrix`. -/
theorem imMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    imMatrix A = A.map fun z ↦ (z.im : ℂ) :=
  rfl

/-- Entrywise formula for `Matrix.imMatrix`. -/
@[simp, grind =]
theorem imMatrix_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    imMatrix A i j = ((A i j).im : ℂ) :=
  rfl

/-- Algebraic expression for the real-part matrix: `reMatrix A = (1 / 2) • (A + A.map star)`. -/
theorem reMatrix_eq {m n : Type*} (A : Matrix m n ℂ) :
    reMatrix A = (1 / 2 : ℂ) • (A + A.map star) := by
  ext i j
  simp only [reMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul,
    Complex.star_def]
  rw [Complex.add_conj]
  push_cast
  ring

/-- Algebraic expression for the imaginary-part matrix:
`imMatrix A = (-(I / 2)) • (A - A.map star)`. -/
theorem imMatrix_eq {m n : Type*} (A : Matrix m n ℂ) :
    imMatrix A = (-(Complex.I / 2)) • (A - A.map star) := by
  ext i j
  simp only [imMatrix_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul,
    Complex.star_def]
  rw [Complex.sub_conj]
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    ((A i j).im : ℂ) = -(-(1 : ℂ)) * ((A i j).im : ℂ) := by ring
    _ = -(Complex.I * Complex.I) * ((A i j).im : ℂ) := by rw [hI]
    _ = -(Complex.I / 2) * (2 * ((A i j).im : ℂ) * Complex.I) := by ring

/-- Concrete non-degenerate `2 × 4` witness: on `G = Matrix.of ![![1, Complex.I], ![0, 1]]`,
`realMPMatrix G` is nonzero and every entry has zero imaginary part. -/
theorem realMPMatrix_fin_two_witness :
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
    realMPMatrix G ≠ 0 ∧ ∀ i j, (realMPMatrix G i j).im = 0 := by
  intro G
  refine ⟨?_, realMPMatrix_im_eq_zero G⟩
  intro h0
  have hex0 : extendedMPMatrix G = 0 := by
    have h1 : (umpTransform 2)ᴴ * extendedMPMatrix G = 0 := by
      calc (umpTransform 2)ᴴ * extendedMPMatrix G
          = realMPMatrix G * (umpTransform 4)ᴴ := by
            rw [realMPMatrix_def, Matrix.mul_assoc, umpTransform_mul_conjTranspose_self,
              Matrix.mul_one]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    calc extendedMPMatrix G
        = umpTransform 2 * ((umpTransform 2)ᴴ * extendedMPMatrix G) := by
          rw [← Matrix.mul_assoc, umpTransform_mul_conjTranspose_self, Matrix.one_mul]
      _ = 0 := by rw [h1, Matrix.mul_zero]
  have h00 := congrFun (congrFun hex0 0) 0
  simp [extendedMPMatrix_apply, G] at h00

end Matrix
