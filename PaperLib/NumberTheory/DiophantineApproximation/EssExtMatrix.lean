/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssLargeCells
public import TauCeti.LinearAlgebra.Matrix.Divisibility

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Exterior power matrices, unimodular integer cell matrices, and Plücker subspaces

This module provides the algebraic and combinatorial core for `EssExterior`:

1. `essFixedMatrix`: the `n + 1` fixed unimodular integer matrices matching `coordForms` and
   `essFormMatrix hn idx`, together with explicit inverses and `{-1, 0, 1}`-minor bounds.
2. `extIndex`, `extEquiv`, `extPowMatrix`: `p`-th exterior power matrices, Cauchy–Binet
   (`extPowMatrix_mul`), transposition, ring-homomorphism functoriality, and invertibility.
3. `essExtDualMatrix`: unimodular integer exterior-dual matrices whose entries and inverse entries
   all lie in `{-1, 0, 1}`.
4. `essWedgeForm`, `pluckerCoords`, `pluckerSubspace`: Laplace wedge linear forms, the Laplace
   determinant identity, and properness of Plücker subspaces for linearly independent bases.
5. `essExtRows`, `essZeroSubspace`, `essZeroLineSubspace`: rational zero-set subspaces with a
   Cramer integer-basis bound (`|entry| ≤ N!`) when `dim ≥ 2` and canonical 1-dimensional line
   identification when `dim = 1`.
-/

public noncomputable section

open Finset Function Matrix Module
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Fixed Unimodular Integer Cell Matrices -/

section FixedMatrices

/-- The `n + 1` fixed integer matrices corresponding to `coordForms` (`k = 0`) and
`essFormMatrix hn idx` (`k = idx.succ`). -/
def essFixedMatrix {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  Fin.cases 1
    (fun idx ↦ Matrix.of fun i j ↦
      if i = ⟨0, hn⟩ then 1 else if j = Equiv.swap ⟨0, hn⟩ idx i then 1 else 0)
    k

@[simp]
theorem essFixedMatrix_zero {n : ℕ} (hn : 0 < n) : essFixedMatrix hn 0 = 1 := by rfl

theorem essFixedMatrix_succ {n : ℕ} (hn : 0 < n) (idx : Fin n) (i j : Fin n) :
    essFixedMatrix hn idx.succ i j =
      if i = ⟨0, hn⟩ then 1 else if j = Equiv.swap ⟨0, hn⟩ idx i then 1 else 0 := by rfl

/-- Explicit inverse of `essFixedMatrix hn k` over `ℤ`. -/
private def essFixedMatrixInv {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℤ :=
  Fin.cases 1
    (fun idx ↦ Matrix.of fun r c ↦
      if r = idx then (if c = ⟨0, hn⟩ then 1 else -1)
      else if c = Equiv.swap ⟨0, hn⟩ idx r then 1 else 0) k

private theorem essFixedMatrix_mul_inv {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    essFixedMatrix hn k * essFixedMatrixInv hn k = 1 := by
  refine Fin.cases ?_ (fun idx ↦ ?_) k
  · simp [essFixedMatrix, essFixedMatrixInv]
  · ext i c
    rw [Matrix.mul_apply, Matrix.one_apply]
    set σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ idx
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      have hsum : ∑ r : Fin n,
          essFixedMatrix hn idx.succ ⟨0, hn⟩ r * essFixedMatrixInv hn idx.succ r c =
          ∑ r : Fin n, essFixedMatrixInv hn idx.succ r c :=
        Finset.sum_congr rfl fun r _ ↦ by simp [essFixedMatrix_succ]
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
      have hidx : essFixedMatrixInv hn idx.succ idx c = if c = ⟨0, hn⟩ then 1 else -1 := by
        simp [essFixedMatrixInv]
      rw [hidx]
      by_cases hc : c = ⟨0, hn⟩
      · subst hc
        have hrest :
            ∑ r ∈ Finset.univ.erase idx, essFixedMatrixInv hn idx.succ r ⟨0, hn⟩ = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : r ≠ idx := (Finset.mem_erase.mp hr).1
          have hσr : (⟨0, hn⟩ : Fin n) ≠ σ r := fun h ↦ hne (by
            have h1 := congrArg σ h
            simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_self] at h1
            exact h1.symm)
          simp [essFixedMatrixInv, hne, σ, hσr]
        simp [hrest]
      · have hmem : σ c ∈ Finset.univ.erase idx := by
          rw [Finset.mem_erase]
          refine ⟨fun h ↦ hc ?_, Finset.mem_univ _⟩
          have h1 := congrArg σ h
          simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
          exact h1
        rw [Finset.sum_eq_single (σ c)]
        · have hne : σ c ≠ idx := (Finset.mem_erase.mp hmem).1
          have hsc : Equiv.swap ⟨0, hn⟩ idx (σ c) = c := Equiv.swap_apply_self _ _ _
          have hc' : (⟨0, hn⟩ : Fin n) ≠ c := fun h ↦ hc h.symm
          simp [essFixedMatrixInv, hne, hc, hc', hsc]
        · intro r hr hrc
          have hne : r ≠ idx := (Finset.mem_erase.mp hr).1
          have hcr : c ≠ Equiv.swap ⟨0, hn⟩ idx r := fun h ↦ hrc (by
            have h1 := congrArg σ h
            simp only [σ, Equiv.swap_apply_self] at h1
            exact h1.symm)
          simp [essFixedMatrixInv, hne, hcr]
        · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_single (σ i)]
      · have hne : σ i ≠ idx := fun h ↦ hi (by
          have h1 := congrArg σ h
          simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right] at h1
          exact h1)
        have hne' : Equiv.swap ⟨0, hn⟩ idx i ≠ idx := hne
        have hsi' : Equiv.swap ⟨0, hn⟩ idx (Equiv.swap ⟨0, hn⟩ idx i) = i :=
          Equiv.swap_apply_self _ _ _
        have hσeq : σ i = Equiv.swap ⟨0, hn⟩ idx i := rfl
        by_cases hic : i = c
        · subst hic
          simp [essFixedMatrix_succ, essFixedMatrixInv, hi, hσeq, hne', hsi']
        · have hci : c ≠ i := fun h ↦ hic h.symm
          simp [essFixedMatrix_succ, essFixedMatrixInv, hi, hσeq, hne', hsi', hic, hci]
      · intro r _ hri
        have hri' : r ≠ Equiv.swap ⟨0, hn⟩ idx i := hri
        simp [essFixedMatrix_succ, hi, hri']
      · intro h; exact absurd (Finset.mem_univ _) h

theorem isUnit_det_essFixedMatrix {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    IsUnit (essFixedMatrix hn k).det := by
  have h := congrArg Matrix.det (essFixedMatrix_mul_inv hn k)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

private theorem essFixedMatrix_inv_eq {n : ℕ} (hn : 0 < n) (k : Fin (n + 1)) :
    (essFixedMatrix hn k)⁻¹ = essFixedMatrixInv hn k :=
  Matrix.inv_eq_right_inv (essFixedMatrix_mul_inv hn k)

theorem exists_essFixedMatrix_of_cell {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    {L : Place K → Fin n → Fin n → K} {v : Place K}
    (hv : L v = coordForms K n v ∨ ∃ idx : Fin n, L v = essFormMatrix hn idx) :
    ∃ k : Fin (n + 1), Matrix.of (L v) = (essFixedMatrix hn k).map (Int.castRingHom K) := by
  rcases hv with h0 | ⟨idx, hidx⟩
  · refine ⟨0, ?_⟩
    rw [h0, essFixedMatrix_zero, coordForms_eq_one]
    ext i j
    simp [Matrix.one_apply]
  · refine ⟨idx.succ, ?_⟩
    ext i j
    rw [hidx, Matrix.of_apply, Matrix.map_apply, essFormMatrix_def, essFixedMatrix_succ]
    split_ifs <;> simp

/-- Every `p × p` integer matrix with entries in `{-1, 0, 1}` and at most one dense row has
determinant in `{-1, 0, 1}`. -/
private theorem abs_det_le_one_of_at_most_one_dense_row :
    ∀ {p : ℕ} (M : Matrix (Fin p) (Fin p) ℤ),
      (∀ i j, |M i j| ≤ 1) →
      (∃ r₀ : Fin p, ∀ i ≠ r₀, ∀ j₁ j₂,
        M i j₁ ≠ 0 → M i j₂ ≠ 0 → j₁ = j₂) →
      |M.det| ≤ 1
  | 0, M, _, _ => by simp
  | 1, M, h1, _ => by simpa [Matrix.det_fin_one] using h1 0 0
  | q + 2, M, h1, ⟨r₀, hsparse⟩ => by
    classical
    obtain ⟨i, hi⟩ : ∃ i : Fin (q + 2), i ≠ r₀ := by
      by_cases h0 : (0 : Fin (q + 2)) = r₀
      · exact ⟨1, fun h ↦ by rw [← h0] at h; exact Fin.zero_ne_one h.symm⟩
      · exact ⟨0, h0⟩
    rw [Matrix.det_succ_row M i]
    by_cases hex : ∃ j₀ : Fin (q + 2), M i j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · have hsub_abs : ∀ a b : Fin (q + 1),
            |(M.submatrix i.succAbove j₀.succAbove) a b| ≤ 1 := fun a b ↦ h1 _ _
        have hsub_sparse :
            ∃ r₁ : Fin (q + 1), ∀ a ≠ r₁, ∀ b₁ b₂,
              (M.submatrix i.succAbove j₀.succAbove) a b₁ ≠ 0 →
              (M.submatrix i.succAbove j₀.succAbove) a b₂ ≠ 0 → b₁ = b₂ := by
          obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin (q + 1), i.succAbove r₁ = r₀ :=
            Fin.exists_succAbove_eq hi.symm
          refine ⟨r₁, fun a ha b₁ b₂ hb₁ hb₂ ↦ ?_⟩
          have ha' : i.succAbove a ≠ r₀ :=
            fun h ↦ ha (Fin.succAbove_right_injective (h.trans hr₁.symm))
          exact Fin.succAbove_right_injective (hsparse _ ha' _ _ hb₁ hb₂)
        have hih := abs_det_le_one_of_at_most_one_dense_row
          (M.submatrix i.succAbove j₀.succAbove) hsub_abs hsub_sparse
        have hsign : |(-1 : ℤ) ^ (i.val + j₀.val)| = 1 := by simp [abs_pow]
        rw [abs_mul, abs_mul, hsign, one_mul]
        calc |M i j₀| * |(M.submatrix i.succAbove j₀.succAbove).det|
            ≤ 1 * 1 := mul_le_mul (h1 i j₀) hih (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro j _ hjj₀
        have h0 : M i j = 0 := by
          by_contra hne
          exact hjj₀ (hsparse i hi j j₀ hne hj₀)
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hex
      simp [hex]

private theorem abs_submatrix_det_le_one_of_at_most_one_dense_row {n p : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (h1 : ∀ i j, |M i j| ≤ 1)
    (hsparse : ∃ r₀ : Fin n, ∀ i ≠ r₀, ∀ j₁ j₂,
      M i j₁ ≠ 0 → M i j₂ ≠ 0 → j₁ = j₂)
    {f g : Fin p → Fin n} (hf : Function.Injective f) (hg : Function.Injective g) :
    |(M.submatrix f g).det| ≤ 1 := by
  rcases p with _ | q
  · simp
  · obtain ⟨r₀, hr₀⟩ := hsparse
    refine abs_det_le_one_of_at_most_one_dense_row (M.submatrix f g) (fun a b ↦ h1 _ _) ?_
    by_cases hex : ∃ a₀ : Fin (q + 1), f a₀ = r₀
    · obtain ⟨a₀, ha₀⟩ := hex
      refine ⟨a₀, fun a ha b₁ b₂ hb₁ hb₂ ↦ ?_⟩
      have hne : f a ≠ r₀ := fun h ↦ ha (hf (h.trans ha₀.symm))
      exact hg (hr₀ (f a) hne (g b₁) (g b₂) hb₁ hb₂)
    · push Not at hex
      refine ⟨0, fun a _ b₁ b₂ hb₁ hb₂ ↦ ?_⟩
      exact hg (hr₀ (f a) (hex a) (g b₁) (g b₂) hb₁ hb₂)

end FixedMatrices

/-! ### Exterior Indices and Exterior Power Matrices (`extPowMatrix`) -/

section ExtPow

/-- Index type for `p`-subsets of `Fin n`. -/
abbrev extIndex (n p : ℕ) := {s : Finset (Fin n) // s.card = p}

/-- Equivalence between `Fin (n.choose p)` and `p`-subsets of `Fin n`. -/
def extEquiv (n p : ℕ) : Fin (n.choose p) ≃ extIndex n p :=
  (Fintype.equivFinOfCardEq (by
    classical
    have hcard : Fintype.card (extIndex n p) =
        ((Finset.univ : Finset (Fin n)).powersetCard p).card := by
      rw [Fintype.card_subtype]
      congr 1; ext s; simp [Finset.mem_powersetCard]
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin])).symm

theorem two_le_choose {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n) : 2 ≤ n.choose p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.choose_succ_succ]
  exact Nat.add_le_add (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- The `p`-th exterior power (compound) matrix of `A : Matrix (Fin n) (Fin n) R`. -/
def extPowMatrix {R : Type*} [CommRing R] {n p : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  Matrix.of fun i j ↦
    (A.submatrix
      (fun a : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property a)
      (fun b : Fin p ↦ (extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property b)).det

theorem extPowMatrix_apply {R : Type*} [CommRing R] {n p : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin (n.choose p)) :
    extPowMatrix (p := p) A i j =
      (A.submatrix
        (fun a : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property a)
        (fun b : Fin p ↦ (extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property b)).det := by
  rfl

@[simp]
theorem extPowMatrix_one {R : Type*} [CommRing R] {n p : ℕ} :
    extPowMatrix (p := p) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  rw [extPowMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    have hsub : (1 : Matrix (Fin n) (Fin n) R).submatrix
        (fun a : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property a)
        (fun b : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property b) = 1 := by
      ext a b
      simp [Matrix.one_apply]
    simp [hsub]
  · simp only [hij, ↓reduceIte]
    have hne : (extEquiv n p i).val ≠ (extEquiv n p j).val := fun h ↦
      hij ((extEquiv n p).injective (Subtype.ext h))
    have hnot : ¬ (extEquiv n p i).val ⊆ (extEquiv n p j).val := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [(extEquiv n p i).property,
          (extEquiv n p j).property]))
    obtain ⟨x, hxi, hxj⟩ := Finset.not_subset.mp hnot
    have hx_range : x ∈ Set.range ((extEquiv n p i).val.orderEmbOfFin
        (extEquiv n p i).property) := by
      rw [Finset.range_orderEmbOfFin]; exact hxi
    obtain ⟨a, ha⟩ := hx_range
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply, ha]
    have hne' : x ≠ (extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property b := fun h ↦
      hxj (h ▸ Finset.orderEmbOfFin_mem _ _ b)
    simp [hne']

theorem extPowMatrix_transpose {R : Type*} [CommRing R] {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    extPowMatrix (p := p) Aᵀ = (extPowMatrix (p := p) A)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, extPowMatrix_apply, extPowMatrix_apply,
    ← Matrix.transpose_submatrix, Matrix.det_transpose]

theorem extPowMatrix_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    extPowMatrix (p := p) (A.map f) = (extPowMatrix (p := p) A).map f := by
  ext i j
  rw [Matrix.map_apply, extPowMatrix_apply, extPowMatrix_apply]
  have hsub : (A.map f).submatrix
      (fun a : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property a)
      (fun b : Fin p ↦ (extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property b) =
      f.mapMatrix (A.submatrix
        (fun a : Fin p ↦ (extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property a)
        (fun b : Fin p ↦ (extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property b)) := by
    ext a b; rfl
  rw [hsub, RingHom.map_det]

/-- **Cauchy–Binet formula**: exterior power is multiplicative,
`extPowMatrix (A * B) = extPowMatrix A * extPowMatrix B`. -/
theorem extPowMatrix_mul {R : Type*} [CommRing R] {n p : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    extPowMatrix (p := p) (A * B) = extPowMatrix (p := p) A * extPowMatrix (p := p) B := by
  ext i j
  rw [extPowMatrix_apply, Matrix.mul_apply, Matrix.det_submatrix_mul_eq_sum]
  exact (Fintype.sum_equiv (κ := Set.powersetCard (Fin n) p) (M := R)
    (extEquiv n p) _ _ fun _ ↦ rfl).symm

theorem isUnit_det_extPowMatrix {R : Type*} [CommRing R] {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    IsUnit (extPowMatrix (p := p) A).det := by
  have hmul : extPowMatrix (p := p) A * extPowMatrix (p := p) A⁻¹ = 1 := by
    rw [← extPowMatrix_mul, Matrix.mul_nonsing_inv A hA, extPowMatrix_one]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact IsUnit.of_mul_eq_one _ hdet

theorem extPowMatrix_inv {R : Type*} [CommRing R] {n p : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    (extPowMatrix (p := p) A)⁻¹ = extPowMatrix (p := p) A⁻¹ :=
  Matrix.inv_eq_right_inv
    (by rw [← extPowMatrix_mul, Matrix.mul_nonsing_inv A hA, extPowMatrix_one])

end ExtPow

/-! ### Fixed Unimodular Exterior-Dual Integer Matrices -/

section ExtDualMatrices

/-- The `n + 1` fixed unimodular integer exterior-dual matrices
`(extPowMatrix (essFixedMatrix hn k)⁻¹)ᵀ`. -/
def essExtDualMatrix {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1)) :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) ℤ :=
  (extPowMatrix (p := p) (essFixedMatrix hn k)⁻¹)ᵀ

theorem essExtDualMatrix_def {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1)) :
    essExtDualMatrix hn p k = (extPowMatrix (p := p) (essFixedMatrix hn k)⁻¹)ᵀ := by
  rfl

theorem isUnit_det_essExtDualMatrix {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1)) :
    IsUnit (essExtDualMatrix hn p k).det := by
  rw [essExtDualMatrix_def, Matrix.det_transpose]
  have hA := isUnit_det_essFixedMatrix hn k
  have hinv : IsUnit ((essFixedMatrix hn k)⁻¹).det := by
    have h := congrArg Matrix.det (Matrix.mul_nonsing_inv (essFixedMatrix hn k) hA)
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h
    exact IsUnit.of_mul_eq_one _ h
  exact isUnit_det_extPowMatrix hinv

theorem inv_essExtDualMatrix {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1)) :
    (essExtDualMatrix hn p k)⁻¹ = (extPowMatrix (p := p) (essFixedMatrix hn k))ᵀ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [essExtDualMatrix_def, ← Matrix.transpose_mul, ← extPowMatrix_mul,
    Matrix.mul_nonsing_inv _ (isUnit_det_essFixedMatrix hn k), extPowMatrix_one,
    Matrix.transpose_one]

theorem abs_extPowMatrix_essFixedMatrix_le_one {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1))
    (i j : Fin (n.choose p)) :
    |((extPowMatrix (p := p) (essFixedMatrix hn k) i j : ℤ) : ℝ)| ≤ 1 := by
  have hint : |extPowMatrix (p := p) (essFixedMatrix hn k) i j| ≤ 1 := by
    rw [extPowMatrix_apply]
    refine abs_submatrix_det_le_one_of_at_most_one_dense_row (essFixedMatrix hn k) ?_ ?_
      ((extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property).injective
      ((extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property).injective
    · refine Fin.cases ?_ (fun idx ↦ ?_) k
      · intro a b; rw [essFixedMatrix_zero, Matrix.one_apply]; split_ifs <;> simp
      · intro a b; rw [essFixedMatrix_succ]; split_ifs <;> simp
    · refine Fin.cases ?_ (fun idx ↦ ?_) k
      · refine ⟨⟨0, hn⟩, fun a _ b₁ b₂ hb₁ hb₂ ↦ ?_⟩
        rw [essFixedMatrix_zero, Matrix.one_apply] at hb₁ hb₂
        have h1 : a = b₁ := by by_contra h; simp [h] at hb₁
        have h2 : a = b₂ := by by_contra h; simp [h] at hb₂
        exact h1.symm.trans h2
      · refine ⟨⟨0, hn⟩, fun a ha b₁ b₂ hb₁ hb₂ ↦ ?_⟩
        rw [essFixedMatrix_succ] at hb₁ hb₂
        simp only [ha, ↓reduceIte] at hb₁ hb₂
        have h1 : b₁ = Equiv.swap ⟨0, hn⟩ idx a := by by_contra h; simp [h] at hb₁
        have h2 : b₂ = Equiv.swap ⟨0, hn⟩ idx a := by by_contra h; simp [h] at hb₂
        exact h1.trans h2.symm
  exact_mod_cast hint

theorem abs_essExtDualMatrix_le_one {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1))
    (i j : Fin (n.choose p)) :
    |(essExtDualMatrix hn p k i j : ℝ)| ≤ 1 := by
  have hint : |essExtDualMatrix hn p k i j| ≤ 1 := by
    rw [essExtDualMatrix_def, Matrix.transpose_apply, essFixedMatrix_inv_eq, extPowMatrix_apply]
    refine abs_submatrix_det_le_one_of_at_most_one_dense_row (essFixedMatrixInv hn k) ?_ ?_
      ((extEquiv n p j).val.orderEmbOfFin (extEquiv n p j).property).injective
      ((extEquiv n p i).val.orderEmbOfFin (extEquiv n p i).property).injective
    · refine Fin.cases ?_ (fun idx ↦ ?_) k
      · intro a b; simp only [essFixedMatrixInv, Fin.cases_zero, Matrix.one_apply]
        split_ifs <;> simp
      · intro a b; simp only [essFixedMatrixInv, Fin.cases_succ, Matrix.of_apply]
        split_ifs <;> simp
    · refine Fin.cases ?_ (fun idx ↦ ?_) k
      · refine ⟨⟨0, hn⟩, fun a _ b₁ b₂ hb₁ hb₂ ↦ ?_⟩
        simp only [essFixedMatrixInv, Fin.cases_zero, Matrix.one_apply] at hb₁ hb₂
        have h1 : a = b₁ := by by_contra h; simp [h] at hb₁
        have h2 : a = b₂ := by by_contra h; simp [h] at hb₂
        exact h1.symm.trans h2
      · refine ⟨idx, fun a ha b₁ b₂ hb₁ hb₂ ↦ ?_⟩
        simp only [essFixedMatrixInv, Fin.cases_succ, Matrix.of_apply, ha,
          ↓reduceIte] at hb₁ hb₂
        have h1 : b₁ = Equiv.swap ⟨0, hn⟩ idx a := by by_contra h; simp [h] at hb₁
        have h2 : b₂ = Equiv.swap ⟨0, hn⟩ idx a := by by_contra h; simp [h] at hb₂
        exact h1.trans h2.symm
  exact_mod_cast hint

theorem abs_essExtDualMatrix_inv_le_one {n : ℕ} (hn : 0 < n) (p : ℕ) (k : Fin (n + 1))
    (i j : Fin (n.choose p)) :
    |((essExtDualMatrix hn p k)⁻¹ i j : ℝ)| ≤ 1 := by
  rw [inv_essExtDualMatrix, Matrix.transpose_apply]
  exact abs_extPowMatrix_essFixedMatrix_le_one hn p k j i

end ExtDualMatrices

/-! ### Laplace Wedge Forms and Plücker Subspaces -/

section Plucker

/-- The `E`-linear Laplace wedge form associated to a `p`-vector `z : Fin (n.choose p) → E` and a
`(p + 1)`-subset `S : extIndex n (p + 1)`. -/
def essWedgeForm {E : Type*} [CommRing E] {n p : ℕ} (z : Fin (n.choose p) → E)
    (S : extIndex n (p + 1)) : (Fin n → E) →ₗ[E] E where
  toFun x := ∑ k : Fin (p + 1),
    ((-1 : E) ^ k.val) * x (S.val.orderEmbOfFin S.property k) *
      z ((extEquiv n p).symm ⟨S.val.erase (S.val.orderEmbOfFin S.property k), by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S.val S.property k), S.property,
          Nat.add_sub_cancel]⟩)
  map_add' x y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem essWedgeForm_apply {E : Type*} [CommRing E] {n p : ℕ} (z : Fin (n.choose p) → E)
    (S : extIndex n (p + 1)) (x : Fin n → E) :
    essWedgeForm z S x = ∑ k : Fin (p + 1),
      ((-1 : E) ^ k.val) * x (S.val.orderEmbOfFin S.property k) *
        z ((extEquiv n p).symm ⟨S.val.erase (S.val.orderEmbOfFin S.property k), by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S.val S.property k), S.property,
            Nat.add_sub_cancel]⟩) := by
  rfl

/-- The `K`-subspace of `Fin n → K` cut out by the Laplace wedge forms of `z` over `E / K`. -/
def pluckerSubspace (K : Type*) [Field K] {E : Type*} [Field E] [Algebra K E]
    {n p : ℕ} (z : Fin (n.choose p) → E) : Submodule K (Fin n → K) :=
  Submodule.comap (LinearMap.pi fun i ↦ (Algebra.linearMap K E).comp (LinearMap.proj i))
    (⨅ S : extIndex n (p + 1), (LinearMap.ker (essWedgeForm z S)).restrictScalars K)

@[simp]
theorem mem_pluckerSubspace {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n p : ℕ} (z : Fin (n.choose p) → E) (x : Fin n → K) :
    x ∈ pluckerSubspace K z ↔
      ∀ S : extIndex n (p + 1), essWedgeForm z S (algebraMap K E ∘ x) = 0 := by
  simp only [pluckerSubspace, Submodule.mem_comap, Submodule.mem_iInf,
    Submodule.restrictScalars_mem, LinearMap.mem_ker]
  rfl

theorem pluckerSubspace_smul {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n p : ℕ} {c : E} (hc : c ≠ 0) (z : Fin (n.choose p) → E) :
    pluckerSubspace K (c • z) = pluckerSubspace K z := by
  ext x
  rw [mem_pluckerSubspace, mem_pluckerSubspace]
  refine forall_congr' fun S ↦ ?_
  have hmul : essWedgeForm (c • z) S (algebraMap K E ∘ x) =
      c * essWedgeForm z S (algebraMap K E ∘ x) := by
    simp only [essWedgeForm_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmul, mul_eq_zero, or_iff_right hc]

theorem pluckerSubspace_algebraMap {K E E' : Type*} [Field K] [Field E] [Field E']
    [Algebra K E] [Algebra E E'] [Algebra K E'] [IsScalarTower K E E']
    {n p : ℕ} (z : Fin (n.choose p) → E) :
    pluckerSubspace K (algebraMap E E' ∘ z) = pluckerSubspace K z := by
  ext x
  rw [mem_pluckerSubspace, mem_pluckerSubspace]
  refine forall_congr' fun S ↦ ?_
  have hmap : essWedgeForm (algebraMap E E' ∘ z) S (algebraMap K E' ∘ x) =
      algebraMap E E' (essWedgeForm z S (algebraMap K E ∘ x)) := by
    simp only [essWedgeForm_apply, Function.comp_apply, map_sum, map_mul, map_pow, map_neg,
      map_one, IsScalarTower.algebraMap_apply K E E']
  rw [hmap, map_eq_zero_iff _ (algebraMap E E').injective]

/-- Plücker coordinates of `p` vectors `u : Fin p → Fin n → E`. -/
def pluckerCoords {E : Type*} [CommRing E] {n p : ℕ} (u : Fin p → Fin n → E) :
    Fin (n.choose p) → E :=
  fun τ ↦
    (Matrix.of fun a b : Fin p ↦
      u a ((extEquiv n p τ).val.orderEmbOfFin (extEquiv n p τ).property b)).det

theorem pluckerCoords_apply {E : Type*} [CommRing E] {n p : ℕ} (u : Fin p → Fin n → E)
    (τ : Fin (n.choose p)) :
    pluckerCoords u τ =
      (Matrix.of fun a b : Fin p ↦
        u a ((extEquiv n p τ).val.orderEmbOfFin (extEquiv n p τ).property b)).det := by
  rfl

/-- **Laplace determinant identity**: `essWedgeForm (pluckerCoords u) S x` equals the determinant
of the `(p + 1) × (p + 1)` matrix with top row `x ∘ e_S` and lower rows `u a ∘ e_S`. -/
theorem essWedgeForm_pluckerCoords_eq_det {E : Type*} [CommRing E] {n p : ℕ}
    (u : Fin p → Fin n → E) (S : extIndex n (p + 1)) (x : Fin n → E) :
    essWedgeForm (pluckerCoords u) S x =
      (Matrix.of (Fin.cons (x ∘ S.val.orderEmbOfFin S.property)
        (fun a b ↦ u a (S.val.orderEmbOfFin S.property b)))).det := by
  set eS := S.val.orderEmbOfFin S.property
  rw [Matrix.det_succ_row_zero, essWedgeForm_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcard : (S.val.erase (eS k)).card = p := by
    rw [Finset.card_erase_of_mem
        (Finset.orderEmbOfFin_mem S.val S.property k), S.property, Nat.add_sub_cancel]
  have hemb : (fun b : Fin p ↦ eS (k.succAbove b)) =
      (S.val.erase (eS k)).orderEmbOfFin hcard := by
    have hsm : StrictMono (fun b : Fin p ↦ eS (k.succAbove b)) :=
      eS.strictMono.comp (Fin.strictMono_succAbove k)
    have hmem : ∀ b : Fin p, eS (k.succAbove b) ∈ S.val.erase (eS k) := fun b ↦
      Finset.mem_erase.mpr
        ⟨fun h ↦ Fin.succAbove_ne k b (eS.injective h), Finset.orderEmbOfFin_mem S.val S.property _⟩
    exact Finset.orderEmbOfFin_unique hcard hmem hsm
  have hsub : (Matrix.of (Fin.cons (x ∘ eS) (fun a b ↦ u a (eS b)))).submatrix
      Fin.succ k.succAbove =
      Matrix.of fun a b : Fin p ↦
        u a (((extEquiv n p ((extEquiv n p).symm ⟨S.val.erase (eS k), hcard⟩)).val).orderEmbOfFin
          ((extEquiv n p ((extEquiv n p).symm ⟨S.val.erase (eS k), hcard⟩)).property) b) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Equiv.apply_symm_apply]
    exact congrArg (u a) (congrFun hemb b)
  simp only [Matrix.of_apply, Fin.cons_zero, Function.comp_apply, pluckerCoords_apply, hsub]
  ring

theorem mem_pluckerSubspace_of_mem_span {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n p : ℕ} (u : Fin p → Fin n → E) {x : Fin n → K}
    (hx : algebraMap K E ∘ x ∈ Submodule.span E (Set.range u)) :
    x ∈ pluckerSubspace K (pluckerCoords u) := by
  rw [mem_pluckerSubspace]
  intro S
  rw [essWedgeForm_pluckerCoords_eq_det]
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  set eS := S.val.orderEmbOfFin S.property
  let M : Matrix (Fin (p + 1)) (Fin (p + 1)) E :=
    Matrix.of (Fin.cons ((algebraMap K E ∘ x) ∘ eS) (fun a b ↦ u a (eS b)))
  have hdep : ¬ LinearIndependent E (fun i ↦ M i) := by
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let g : Fin (p + 1) → E := Fin.cons (-1) c
    have hg0 : ∑ i : Fin (p + 1), g i • M i = 0 := by
      funext b
      rw [Finset.sum_apply, Fin.sum_univ_succ]
      simp only [g, M, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
        Matrix.of_apply, Function.comp_apply, neg_one_mul, Pi.zero_apply]
      have hcb : (∑ a : Fin p, c a • u a) (eS b) = (algebraMap K E ∘ x) (eS b) :=
        congrFun hc (eS b)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hcb
      rw [hcb]; ring
    have h0 := hli g hg0 0
    simp [g] at h0
  by_contra hdet
  exact hdep (Matrix.linearIndependent_row_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)))

theorem pluckerSubspace_lt_top_of_linearIndependent {K E : Type*} [Field K] [Field E] [Algebra K E]
    {n p : ℕ} (hpn : p < n) {u : Fin n → Fin n → E} (hu : LinearIndependent E u) :
    pluckerSubspace K (pluckerCoords (fun a : Fin p ↦ u ⟨a.val, by omega⟩)) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  let up : Fin p → Fin n → E := fun a ↦ u ⟨a.val, by omega⟩
  have hzero : ∀ (S : extIndex n (p + 1)) (v : Fin n → E),
      essWedgeForm (pluckerCoords up) S v = 0 := by
    intro S v
    have hv : v = ∑ j : Fin n,
        v j • (algebraMap K E ∘ (Pi.single j (1 : K) : Fin n → K)) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne (Ne.symm hk)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul]
    have hmem : (Pi.single j (1 : K) : Fin n → K) ∈ pluckerSubspace K (pluckerCoords up) := by
      rw [htop]; trivial
    rw [(mem_pluckerSubspace _ _).mp hmem S, smul_zero]
  have hunitU : IsUnit (Matrix.of u).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hu)
  have hunitExt := isUnit_det_extPowMatrix (p := p + 1) hunitU
  let s₀ : Finset (Fin n) :=
    Finset.univ.image (fun a : Fin (p + 1) ↦ (⟨a.val, by omega⟩ : Fin n))
  have hs₀ : s₀.card = p + 1 := by
    have hinj : Function.Injective (fun a : Fin (p + 1) ↦ (⟨a.val, by omega⟩ : Fin n)) :=
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let I₀ : Fin (n.choose (p + 1)) := (extEquiv n (p + 1)).symm ⟨s₀, hs₀⟩
  have heI₀ : (fun a : Fin (p + 1) ↦ (⟨a.val, by omega⟩ : Fin n)) =
      (extEquiv n (p + 1) I₀).val.orderEmbOfFin (extEquiv n (p + 1) I₀).property := by
    have hsm : StrictMono (fun a : Fin (p + 1) ↦ (⟨a.val, by omega⟩ : Fin n)) :=
      fun a b hab ↦ hab
    have hmem : ∀ a : Fin (p + 1),
        (⟨a.val, by omega⟩ : Fin n) ∈ (extEquiv n (p + 1) I₀).val := by
      intro a
      simp only [I₀, Equiv.apply_symm_apply, s₀]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    exact Finset.orderEmbOfFin_unique (extEquiv n (p + 1) I₀).property hmem hsm
  have hrow0 : ∀ J : Fin (n.choose (p + 1)),
      extPowMatrix (p := p + 1) (Matrix.of u) I₀ J = 0 := by
    intro J
    rw [extPowMatrix_apply]
    let S : extIndex n (p + 1) := extEquiv n (p + 1) J
    have hdet0 := hzero S (u ⟨p, hpn⟩)
    rw [essWedgeForm_pluckerCoords_eq_det] at hdet0
    let σ : Equiv.Perm (Fin (p + 1)) :=
      { toFun := fun a ↦ if h : a.val < p then (⟨a.val, h⟩ : Fin p).succ else 0
        invFun := Fin.cons ⟨p, Nat.lt_succ_self p⟩ Fin.castSucc
        left_inv := fun a ↦ by
          by_cases h : a.val < p
          · simp only [h, ↓reduceDIte, Fin.cons_succ]; rfl
          · have hap : a.val = p := by omega
            have ha : a = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext hap
            simp [ha]
        right_inv := fun a ↦ Fin.cases (by simp) (fun b ↦ by simp [b.isLt]) a }
    have hsub : (Matrix.of u).submatrix
        (fun a : Fin (p + 1) ↦
          (extEquiv n (p + 1) I₀).val.orderEmbOfFin (extEquiv n (p + 1) I₀).property a)
        (fun b : Fin (p + 1) ↦ S.val.orderEmbOfFin S.property b) =
        (Matrix.of (Fin.cons (u ⟨p, hpn⟩ ∘ S.val.orderEmbOfFin S.property)
          (fun a b ↦ up a (S.val.orderEmbOfFin S.property b)))).submatrix σ id := by
      ext a b
      have haI := (congrFun heI₀ a).symm
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, haI, σ, Equiv.coe_fn_mk]
      split_ifs with h
      · simp only [Fin.cons_succ, up]
      · have hap : a.val = p := by omega
        have haeq : (⟨a.val, by omega⟩ : Fin n) = ⟨p, hpn⟩ := Fin.ext hap
        simp [haeq]
    rw [hsub, Matrix.det_permute, hdet0, mul_zero]
  exact hunitExt.ne_zero (Matrix.det_eq_zero_of_row_eq_zero I₀ hrow0)

end Plucker

/-! ### Rational Zero-Set Subspaces, Cramer Integer Basis, and Canonical Lines -/

section ZeroSubspace

/-- Enumeration of all `(n + 1) * n.choose p` rows of `extPowMatrix (essFixedMatrix hn k)`
for `k : Fin (n + 1)`. -/
def essExtRows {n : ℕ} (hn : 0 < n) (p : ℕ) :
    Fin ((n + 1) * n.choose p) → Fin (n.choose p) → ℤ :=
  fun idx ↦
    let pair := finProdFinEquiv.symm idx
    extPowMatrix (p := p) (essFixedMatrix hn pair.1) pair.2

theorem essExtRows_apply {n : ℕ} (hn : 0 < n) (p : ℕ) (idx : Fin ((n + 1) * n.choose p))
    (j : Fin (n.choose p)) :
    essExtRows hn p idx j =
      extPowMatrix (p := p) (essFixedMatrix hn (finProdFinEquiv.symm idx).1)
        (finProdFinEquiv.symm idx).2 j := by
  rfl

theorem abs_essExtRows_le_one {n : ℕ} (hn : 0 < n) (p : ℕ) (idx : Fin ((n + 1) * n.choose p))
    (j : Fin (n.choose p)) :
    |(essExtRows hn p idx j : ℝ)| ≤ 1 :=
  abs_extPowMatrix_essFixedMatrix_le_one hn p _ _ j

private def dotProductLin {F : Type*} [CommRing F] {N : ℕ} (v : Fin N → F) :
    (Fin N → F) →ₗ[F] F where
  toFun x := v ⬝ᵥ x
  map_add' x y := dotProduct_add v x y
  map_smul' c x := by simp [dotProduct_smul]

/-- The rational subspace of `Fin (n.choose p) → ℚ` orthogonal to all rows `essExtRows hn p idx`
with `idx ∈ Z`. -/
def essZeroSubspace {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p))) : Submodule ℚ (Fin (n.choose p) → ℚ) :=
  ⨅ idx ∈ Z, LinearMap.ker (dotProductLin (fun j ↦ (essExtRows hn p idx j : ℚ)))

@[simp]
theorem mem_essZeroSubspace {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p))) (x : Fin (n.choose p) → ℚ) :
    x ∈ essZeroSubspace hn p Z ↔
      ∀ idx ∈ Z, (fun j ↦ (essExtRows hn p idx j : ℚ)) ⬝ᵥ x = 0 := by
  simp [essZeroSubspace, Submodule.mem_iInf, dotProductLin]

/-- Determinant bound for a matrix with all integer entries in `{-1, 0, 1}`: `|M.det| ≤ r!`. -/
private theorem abs_det_le_factorial_of_abs_le_one {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : ∀ a b, |(M a b : ℝ)| ≤ 1) :
    |(M.det : ℝ)| ≤ (r.factorial : ℝ) := by
  rw [Matrix.det_apply, Int.cast_sum]
  calc |∑ σ : Equiv.Perm (Fin r),
          ((Equiv.Perm.sign σ • ∏ a : Fin r, M (σ a) a : ℤ) : ℝ)|
      ≤ ∑ σ : Equiv.Perm (Fin r),
          |((Equiv.Perm.sign σ • ∏ a : Fin r, M (σ a) a : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (1 : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp only [h, one_smul, Int.cast_prod, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun a _ ↦ abs_nonneg _) (fun a _ ↦ hM (σ a) a)
        · simp only [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul,
            Int.cast_neg, abs_neg, Int.cast_prod, Finset.abs_prod]
          exact Finset.prod_le_one₀ (fun a _ ↦ abs_nonneg _) (fun a _ ↦ hM (σ a) a)
    _ = (r.factorial : ℝ) := by simp [Fintype.card_perm]

/-- Extracts `r = N - finrank ℚ (essZeroSubspace hn p Z)` spanning rows from `Z` and `r` pivot
columns forming an invertible `r × r` integer submatrix. -/
private theorem exists_pivot_submatrix_essZeroSubspace {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p))) :
    let r := n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z)
    ∃ (rows : Fin r → Fin ((n + 1) * n.choose p)) (piv : Fin r → Fin (n.choose p)),
      (∀ a, rows a ∈ Z) ∧
      Function.Injective piv ∧
      (Matrix.of fun a b : Fin r ↦ essExtRows hn p (rows a) (piv b)).det ≠ 0 ∧
      (∀ idx ∈ Z, (fun j ↦ (essExtRows hn p idx j : ℚ)) ∈
        Submodule.span ℚ (Set.range fun a : Fin r ↦
          fun j ↦ (essExtRows hn p (rows a) j : ℚ))) := by
  classical
  let Rrow : Fin ((n + 1) * n.choose p) → Fin (n.choose p) → ℚ :=
    fun idx j ↦ (essExtRows hn p idx j : ℚ)
  let MZ : Matrix Z (Fin (n.choose p)) ℚ := Matrix.of fun idx j ↦ Rrow idx.val j
  have hker : LinearMap.ker MZ.mulVecLin = essZeroSubspace hn p Z := by
    ext x
    rw [LinearMap.mem_ker, mem_essZeroSubspace]
    constructor
    · intro h idx hidx
      simpa [MZ, mulVec] using congrFun h ⟨idx, hidx⟩
    · intro h
      funext ⟨idx, hidx⟩
      simpa [MZ, mulVec] using h idx hidx
  let W : Submodule ℚ (Fin (n.choose p) → ℚ) := Submodule.span ℚ (Rrow '' (Z : Set _))
  have hW_eq : W = Submodule.span ℚ (Set.range fun idx : Z ↦ Rrow idx.val) := by
    dsimp only [W]; congr 1; ext w; simp [Set.mem_range, Set.mem_image]
  have hrangeT : LinearMap.range MZᵀ.mulVecLin = W := by
    ext v
    rw [hW_eq, LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun c ↦ ?_
    constructor <;> intro h <;>
      (funext j; simpa [MZ, mulVec, vecMul, dotProduct, mul_comm] using congrFun h j)
  have hdim_sum :
      Module.finrank ℚ W + Module.finrank ℚ (essZeroSubspace hn p Z) = n.choose p := by
    have h1 := LinearMap.finrank_range_add_finrank_ker MZ.mulVecLin
    rw [hker, Module.finrank_fin_fun] at h1
    have h2 : Module.finrank ℚ (LinearMap.range MZ.mulVecLin) = Module.finrank ℚ W := by
      rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose MZ,
        ← Matrix.finrank_range_mulVecLin, hrangeT]
    omega
  set r := n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z)
  have hdimW : Module.finrank ℚ W = r := by omega
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Rrow '' (Z : Set _))
  have ht_fin : t.Finite := ((Z.finite_toSet).image Rrow).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have ht_card : Fintype.card t = r := by
    have hfin := finrank_span_eq_card ht_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ht_span] at hfin
    rw [← hdimW, hfin]
  let e_t : Fin r ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
  have hpre : ∀ a : Fin r,
      ∃ idx : Fin ((n + 1) * n.choose p), idx ∈ Z ∧ Rrow idx = (e_t a).val :=
    fun a ↦ ht_sub (e_t a).property
  choose rows hrowsZ hrowsEq using hpre
  have hrows_span : Submodule.span ℚ (Set.range (Rrow ∘ rows)) = W := by
    have hrange : Set.range (Rrow ∘ rows) = t := by
      ext w; constructor
      · rintro ⟨a, rfl⟩; simp only [Function.comp_apply, hrowsEq a]; exact (e_t a).property
      · intro hw; exact ⟨e_t.symm ⟨w, hw⟩, by simp [hrowsEq]⟩
    rw [hrange, ht_span]
  let Mr : Matrix (Fin r) (Fin (n.choose p)) ℚ := Matrix.of fun a j ↦ Rrow (rows a) j
  have hMr_rank : Mr.rank = r := by
    rw [← Matrix.rank_transpose]
    have hrange_MrT :
        LinearMap.range Mrᵀ.mulVecLin = Submodule.span ℚ (Set.range (Rrow ∘ rows)) := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      refine exists_congr fun c ↦ ?_
      constructor <;> intro h <;>
        (funext j; simpa [Mr, mulVec, vecMul, dotProduct, mul_comm] using congrFun h j)
    rw [← Matrix.finrank_range_mulVecLin, hrange_MrT, hrows_span]
    exact hdimW
  have hcol_span :
      Submodule.span ℚ
        (Set.range fun j : Fin (n.choose p) ↦ fun a : Fin r ↦ Mr a j) = ⊤ := by
    have hrange_Mr : LinearMap.range Mr.mulVecLin =
        Submodule.span ℚ (Set.range fun j : Fin (n.choose p) ↦ fun a : Fin r ↦ Mr a j) := by
      ext v
      rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
      refine exists_congr fun c ↦ ?_
      constructor <;> intro h <;>
        (funext a; simpa [Mr, mulVec, dotProduct, mul_comm] using congrFun h a)
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← hrange_Mr, Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun]
    exact hMr_rank
  obtain ⟨sc, hsc_sub, hsc_span, hsc_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun j : Fin (n.choose p) ↦ fun a : Fin r ↦ Mr a j)
  have hsc_fin : sc.Finite := (Set.finite_range _).subset hsc_sub
  let _ : Fintype sc := hsc_fin.fintype
  have hsc_card : Fintype.card sc = r := by
    have hfin := finrank_span_eq_card hsc_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hsc_span, hcol_span, finrank_top,
      Module.finrank_fin_fun] at hfin
    exact hfin.symm
  let e_c : Fin r ≃ sc := (Fintype.equivFinOfCardEq hsc_card).symm
  have hcpre : ∀ b : Fin r, ∃ j : Fin (n.choose p), (fun a : Fin r ↦ Mr a j) = (e_c b).val :=
    fun b ↦ hsc_sub (e_c b).property
  choose piv hpivEq using hcpre
  have hpiv_li : LinearIndependent ℚ (fun b : Fin r ↦ fun a : Fin r ↦ Mr a (piv b)) := by
    have hcomp : (fun b : Fin r ↦ fun a : Fin r ↦ Mr a (piv b)) =
        (fun x : sc ↦ x.val) ∘ e_c := funext hpivEq
    rw [hcomp]
    exact hsc_li.comp e_c e_c.injective
  have hpiv_inj : Function.Injective piv := fun b₁ b₂ h ↦
    hpiv_li.injective (by funext a; rw [h])
  have hdet_ne : (Matrix.of fun a b : Fin r ↦ essExtRows hn p (rows a) (piv b)).det ≠ 0 := by
    intro h0
    let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a b ↦ essExtRows hn p (rows a) (piv b)
    let Aℚ : Matrix (Fin r) (Fin r) ℚ := (Int.castRingHom ℚ).mapMatrix A
    have hAℚ_det : Aℚ.det = 0 := by
      dsimp only [Aℚ]; rw [← (Int.castRingHom ℚ).map_det A, h0, map_zero]
    have hunit : IsUnit Aℚᵀ := Matrix.linearIndependent_row_iff_isUnit.mp hpiv_li
    have hdetu : IsUnit Aℚ.det := by
      rw [← Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hunit
    exact hdetu.ne_zero hAℚ_det
  refine ⟨rows, piv, hrowsZ, hpiv_inj, hdet_ne, fun idx hidx ↦ ?_⟩
  change Rrow idx ∈ Submodule.span ℚ (Set.range (Rrow ∘ rows))
  rw [hrows_span]
  exact Submodule.subset_span (Set.mem_image_of_mem Rrow hidx)

/-- If a nonzero vector over a characteristic-zero field `E` is orthogonal to all rows in `Z`,
then `essZeroSubspace hn p Z` has rational dimension at least `1`. -/
theorem one_le_finrank_essZeroSubspace_of_exists_nonzero {E : Type*} [Field E] [CharZero E]
    {n : ℕ} (hn : 0 < n) (p : ℕ) (Z : Finset (Fin ((n + 1) * n.choose p)))
    {z : Fin (n.choose p) → E} (hz : z ≠ 0)
    (hZ : ∀ idx ∈ Z, (fun j ↦ (essExtRows hn p idx j : E)) ⬝ᵥ z = 0) :
    1 ≤ Module.finrank ℚ (essZeroSubspace hn p Z) := by
  by_contra hlt
  have h0 : Module.finrank ℚ (essZeroSubspace hn p Z) = 0 := by omega
  obtain ⟨rows, piv, hrowsZ, hpiv_inj, hdet_ne, _⟩ :=
    exists_pivot_submatrix_essZeroSubspace hn p Z
  have hr : n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z) = n.choose p := by omega
  let A : Matrix (Fin (n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z)))
      (Fin (n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z))) ℤ :=
    Matrix.of fun a b ↦ essExtRows hn p (rows a) (piv b)
  let AE : Matrix _ _ E := (Int.castRingHom E).mapMatrix A
  have hpiv_bij : Function.Bijective piv :=
    (Fintype.bijective_iff_injective_and_card piv).mpr ⟨hpiv_inj, by simp [hr]⟩
  have hAE_det : AE.det ≠ 0 := by
    dsimp only [AE]; rw [← (Int.castRingHom E).map_det A]
    exact Int.cast_ne_zero.mpr hdet_ne
  have hAE_mul : AE *ᵥ (z ∘ piv) = 0 := by
    funext a
    simp only [mulVec, dotProduct, AE, A, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Int.coe_castRingHom, Function.comp_apply, Pi.zero_apply]
    have hsum := Fintype.sum_equiv (Equiv.ofBijective piv hpiv_bij)
      (fun b ↦ (essExtRows hn p (rows a) (piv b) : E) * z (piv b))
      (fun j ↦ (essExtRows hn p (rows a) j : E) * z j) (fun _ ↦ rfl)
    rw [hsum]
    exact hZ (rows a) (hrowsZ a)
  have hzpiv0 : z ∘ piv = 0 := by
    have hunit : IsUnit AE.det := isUnit_iff_ne_zero.mpr hAE_det
    have := congrArg (AE⁻¹ *ᵥ ·) hAE_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AE hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
    exact this
  apply hz
  funext j
  obtain ⟨b, rfl⟩ := hpiv_bij.2 j
  exact congrFun hzpiv0 b

/-- **Cramer integer-basis lemma**: if `2 ≤ finrank ℚ (essZeroSubspace hn p Z)`, there exist two
integer vectors `b₁, b₂` in `essZeroSubspace hn p Z` that are linearly independent over every
characteristic-zero field `E` and satisfy `|b_t j| ≤ (n.choose p)!`. -/
theorem exists_cramer_int_basis_essZeroSubspace {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p)))
    (hdim : 2 ≤ Module.finrank ℚ (essZeroSubspace hn p Z)) :
    ∃ b₁ b₂ : Fin (n.choose p) → ℤ,
      (∀ (E : Type*) [Field E] [CharZero E],
        LinearIndependent E ![fun j ↦ (b₁ j : E), fun j ↦ (b₂ j : E)]) ∧
      (∀ idx ∈ Z, essExtRows hn p idx ⬝ᵥ b₁ = 0) ∧
      (∀ idx ∈ Z, essExtRows hn p idx ⬝ᵥ b₂ = 0) ∧
      (∀ j, |(b₁ j : ℝ)| ≤ ((n.choose p).factorial : ℝ)) ∧
      (∀ j, |(b₂ j : ℝ)| ≤ ((n.choose p).factorial : ℝ)) := by
  classical
  let r := n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z)
  have hrN : r + 2 ≤ n.choose p := by
    have hle : Module.finrank ℚ (essZeroSubspace hn p Z) ≤ n.choose p := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (essZeroSubspace hn p Z)
    omega
  obtain ⟨rows, piv, hrowsZ, hpiv_inj, hdet_ne, hspan⟩ :=
    exists_pivot_submatrix_essZeroSubspace hn p Z
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a b ↦ essExtRows hn p (rows a) (piv b)
  let nonpiv : Finset (Fin (n.choose p)) := Finset.univ \ Finset.univ.image piv
  have hcard_np : 2 ≤ nonpiv.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < nonpiv.card)
  have hc₁_np : ∀ b : Fin r, piv b ≠ c₁ := fun b h ↦
    (Finset.mem_sdiff.mp hc₁).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  have hc₂_np : ∀ b : Fin r, piv b ≠ c₂ := fun b h ↦
    (Finset.mem_sdiff.mp hc₂).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  let mkVec : Fin (n.choose p) → Fin (n.choose p) → ℤ := fun c j ↦
    if j = c then A.det
    else if h : ∃ b : Fin r, piv b = j then
      -(A.adjugate *ᵥ (fun a : Fin r ↦ essExtRows hn p (rows a) c)) (Classical.choose h)
    else 0
  have hmk_piv : ∀ c (b : Fin r), (∀ b', piv b' ≠ c) →
      mkVec c (piv b) = -(A.adjugate *ᵥ (fun a : Fin r ↦ essExtRows hn p (rows a) c)) b := by
    intro c b hc
    have hne : piv b ≠ c := hc b
    have hex : ∃ b' : Fin r, piv b' = piv b := ⟨b, rfl⟩
    simp only [mkVec, hne, ↓reduceIte, hex, ↓reduceDIte]
    have hch : Classical.choose hex = b := hpiv_inj (Classical.choose_spec hex)
    rw [hch]
  have hmk_orth : ∀ c, (∀ b : Fin r, piv b ≠ c) →
      ∀ idx ∈ Z, essExtRows hn p idx ⬝ᵥ mkVec c = 0 := by
    intro c hc
    have hrows_orth : ∀ a : Fin r, essExtRows hn p (rows a) ⬝ᵥ mkVec c = 0 := by
      intro a
      rw [dotProduct]
      let S : Finset (Fin (n.choose p)) := insert c (Finset.univ.image piv)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hcnot : c ∉ Finset.univ.image piv := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hc
        rw [Finset.sum_insert hcnot, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hpiv_inj h)]
        have h1 : mkVec c c = A.det := by simp [mkVec]
        rw [h1]
        have h2 : ∑ b : Fin r, essExtRows hn p (rows a) (piv b) * mkVec c (piv b) =
            -(A.det * essExtRows hn p (rows a) c) := by
          calc ∑ b : Fin r, essExtRows hn p (rows a) (piv b) * mkVec c (piv b)
              = ∑ b : Fin r, A a b *
                  (-(A.adjugate *ᵥ (fun a' : Fin r ↦ essExtRows hn p (rows a') c)) b) :=
                Finset.sum_congr rfl fun b _ ↦ by rw [hmk_piv c b hc]; rfl
            _ = -(A *ᵥ (A.adjugate *ᵥ (fun a' : Fin r ↦ essExtRows hn p (rows a') c))) a := by
                simp [mulVec, dotProduct, Finset.sum_neg_distrib]
            _ = -((A * A.adjugate) *ᵥ (fun a' : Fin r ↦ essExtRows hn p (rows a') c)) a := by
                rw [Matrix.mulVec_mulVec]
            _ = -(A.det * essExtRows hn p (rows a) c) := by
                rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]; simp
        rw [h2]; ring
      · intro j _ hjS
        have hjc : j ≠ c := fun h ↦ hjS (h ▸ Finset.mem_insert_self c _)
        have hjnp : ¬ ∃ b : Fin r, piv b = j := by
          rintro ⟨b, rfl⟩
          exact hjS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem piv (Finset.mem_univ b)))
        simp [mkVec, hjc, hjnp]
    intro idx hidx
    have hmem := hspan idx hidx
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hq : ((essExtRows hn p idx ⬝ᵥ mkVec c : ℤ) : ℚ) = 0 := by
      have hrewrite : ((essExtRows hn p idx ⬝ᵥ mkVec c : ℤ) : ℚ) =
          (fun j ↦ (essExtRows hn p idx j : ℚ)) ⬝ᵥ (fun j ↦ (mkVec c j : ℚ)) := by
        simp [dotProduct]
      rw [hrewrite, ← hg, sum_dotProduct]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul]
      have haq : (fun j ↦ (essExtRows hn p (rows a) j : ℚ)) ⬝ᵥ
          (fun j ↦ (mkVec c j : ℚ)) = 0 := by
        have := congrArg (Int.cast : ℤ → ℚ) (hrows_orth a)
        simpa [dotProduct] using this
      rw [haq, mul_zero]
    exact Int.cast_eq_zero.mp hq
  have hmk_bound : ∀ c j, |(mkVec c j : ℝ)| ≤ ((n.choose p).factorial : ℝ) := by
    intro c j
    have hr_le : (r.factorial : ℝ) ≤ ((n.choose p).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    by_cases hjc : j = c
    · simp only [mkVec, hjc, ↓reduceIte]
      exact (abs_det_le_factorial_of_abs_le_one A
        (fun a b ↦ abs_essExtRows_le_one hn p _ _)).trans hr_le
    · by_cases hex : ∃ b : Fin r, piv b = j
      · simp only [mkVec, hjc, ↓reduceIte, hex, ↓reduceDIte, Int.cast_neg, abs_neg]
        rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        refine (abs_det_le_factorial_of_abs_le_one _ fun a b ↦ ?_).trans hr_le
        rw [Matrix.updateCol_apply]
        split_ifs <;> exact abs_essExtRows_le_one hn p _ _
      · simp only [mkVec, hjc, ↓reduceIte, hex, ↓reduceDIte, Int.cast_zero, abs_zero]
        positivity
  refine ⟨mkVec c₁, mkVec c₂, ?_, hmk_orth c₁ hc₁_np, hmk_orth c₂ hc₂_np,
    hmk_bound c₁, hmk_bound c₂⟩
  intro E _ _
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1c1 : mkVec c₁ c₁ = A.det := by simp [mkVec]
  have h1c2 : mkVec c₁ c₂ = 0 := by
    have hnp : ¬ ∃ b : Fin r, piv b = c₂ := by rintro ⟨b, hb⟩; exact hc₂_np b hb
    simp [mkVec, hc12.symm, hnp]
  have h2c1 : mkVec c₂ c₁ = 0 := by
    have hnp : ¬ ∃ b : Fin r, piv b = c₁ := by rintro ⟨b, hb⟩; exact hc₁_np b hb
    simp [mkVec, hc12, hnp]
  have h2c2 : mkVec c₂ c₂ = A.det := by simp [mkVec]
  have hdetE : (A.det : E) ≠ 0 := Int.cast_ne_zero.mpr hdet_ne
  fin_cases i
  · have h := congrFun hg c₁
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h1c1, h2c1, Int.cast_zero, mul_zero, add_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hdetE
  · have h := congrFun hg c₂
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h1c2, h2c2, Int.cast_zero, mul_zero, zero_add, Pi.zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_right hdetE

/-- Helper solving a codimension-1 integer linear system over any characteristic-zero field `F`. -/
private theorem solve_codim_one_of_pivot {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 0 < n) (p r : ℕ)
    (rows : Fin r → Fin ((n + 1) * n.choose p)) (piv : Fin r → Fin (n.choose p))
    (hpiv_inj : Function.Injective piv) (c₀ : Fin (n.choose p))
    (hc₀_np : ∀ b : Fin r, piv b ≠ c₀)
    (huniv : (Finset.univ : Finset (Fin (n.choose p))) = insert c₀ (Finset.univ.image piv))
    (hdet_ne : (Matrix.of fun a b : Fin r ↦ essExtRows hn p (rows a) (piv b)).det ≠ 0)
    (w : Fin (n.choose p) → F)
    (hw : ∀ a : Fin r, (fun j ↦ (essExtRows hn p (rows a) j : F)) ⬝ᵥ w = 0) :
    let Aℚ : Matrix (Fin r) (Fin r) ℚ :=
      (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b ↦ essExtRows hn p (rows a) (piv b))
    let colℚ : Fin r → ℚ := fun a ↦ (essExtRows hn p (rows a) c₀ : ℚ)
    ∀ b : Fin r, w (piv b) = w c₀ * ((-(Aℚ⁻¹ *ᵥ colℚ) b : ℚ) : F) := by
  intro Aℚ colℚ
  have hAℚ_unit : IsUnit Aℚ.det := by
    dsimp only [Aℚ]; rw [← (Int.castRingHom ℚ).map_det]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hdet_ne)
  let AF : Matrix (Fin r) (Fin r) F := (Rat.castHom F).mapMatrix Aℚ
  have hAF_inv : AF⁻¹ = (Rat.castHom F).mapMatrix Aℚ⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← map_mul, Matrix.mul_nonsing_inv Aℚ hAℚ_unit, map_one]
  have hmul : AF *ᵥ (w ∘ piv) = -(w c₀) • (fun a : Fin r ↦ (colℚ a : F)) := by
    funext a
    have ha := hw a
    rw [dotProduct, huniv, Finset.sum_insert (by simp [hc₀_np]),
      Finset.sum_image (fun b₁ _ b₂ _ h ↦ hpiv_inj h)] at ha
    have h1 : (AF *ᵥ (w ∘ piv)) a =
        ∑ b : Fin r, (essExtRows hn p (rows a) (piv b) : F) * w (piv b) := by
      simp [AF, Aℚ, mulVec, dotProduct]
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul, colℚ, Rat.cast_intCast]
    linear_combination ha
  have hAF_unit : IsUnit AF.det := by
    dsimp only [AF]; rw [← (Rat.castHom F).map_det Aℚ]
    exact hAℚ_unit.map (Rat.castHom F)
  have hinv := congrArg (AF⁻¹ *ᵥ ·) hmul
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul AF hAF_unit, Matrix.one_mulVec,
    Matrix.mulVec_smul, hAF_inv] at hinv
  intro b
  have hb := congrFun hinv b
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hb
  rw [hb]
  have hmap_mv : ((Rat.castHom F).mapMatrix Aℚ⁻¹ *ᵥ fun a ↦ (colℚ a : F)) b =
      ((Aℚ⁻¹ *ᵥ colℚ) b : F) := by
    simp [mulVec, dotProduct]
  rw [hmap_mv]
  simp [neg_mul, mul_neg]

/-- Canonical `K`-subspace associated to a 1-dimensional `essZeroSubspace hn p Z` (defined as `⊥`
when `finrank ℚ (essZeroSubspace hn p Z) ≠ 1`). -/
def essZeroLineSubspace (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p))) : Submodule K (Fin n → K) := by
  classical
  exact if h : Module.finrank ℚ (essZeroSubspace hn p Z) = 1 then
    let v : Fin (n.choose p) → ℚ :=
      Classical.choose (show ∃ v : Fin (n.choose p) → ℚ,
          v ∈ essZeroSubspace hn p Z ∧ v ≠ 0 by
        have hne : essZeroSubspace hn p Z ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h; omega
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨v, hv, hv0⟩)
    pluckerSubspace K (fun j ↦ (v j : K))
  else ⊥

/-- **1-dim line identification**: when `finrank ℚ (essZeroSubspace hn p Z) = 1`, any nonzero
vector `z : Fin (n.choose p) → E` orthogonal to all rows in `Z` defines the same Plücker subspace
over `K` as `essZeroLineSubspace K hn p Z`. -/
theorem pluckerSubspace_eq_essZeroLineSubspace {K E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] {n : ℕ} (hn : 0 < n) (p : ℕ)
    (Z : Finset (Fin ((n + 1) * n.choose p)))
    (hdim : Module.finrank ℚ (essZeroSubspace hn p Z) = 1)
    {z : Fin (n.choose p) → E} (hz : z ≠ 0)
    (hZ : ∀ idx ∈ Z, (fun j ↦ (essExtRows hn p idx j : E)) ⬝ᵥ z = 0) :
    pluckerSubspace K z = essZeroLineSubspace K hn p Z := by
  classical
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hex : ∃ v : Fin (n.choose p) → ℚ, v ∈ essZeroSubspace hn p Z ∧ v ≠ 0 := by
    have hne : essZeroSubspace hn p Z ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hdim; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv, hv0⟩
  have hdef : essZeroLineSubspace K hn p Z =
      pluckerSubspace K (fun j ↦ ((Classical.choose hex j : ℚ) : K)) := by
    simp only [essZeroLineSubspace, hdim, ↓reduceDIte]
  rw [hdef]
  let v : Fin (n.choose p) → ℚ := Classical.choose hex
  have hv_mem : v ∈ essZeroSubspace hn p Z := (Classical.choose_spec hex).1
  have hv_ne : v ≠ 0 := (Classical.choose_spec hex).2
  let r := n.choose p - Module.finrank ℚ (essZeroSubspace hn p Z)
  have hN1 : 1 ≤ n.choose p := by
    have hle : Module.finrank ℚ (essZeroSubspace hn p Z) ≤ n.choose p := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (essZeroSubspace hn p Z)
    omega
  obtain ⟨rows, piv, hrowsZ, hpiv_inj, hdet_ne, _⟩ :=
    exists_pivot_submatrix_essZeroSubspace hn p Z
  let nonpiv : Finset (Fin (n.choose p)) := Finset.univ \ Finset.univ.image piv
  have hcard_np : nonpiv.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ hpiv_inj, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hcard_np
  have hc₀_np : ∀ b : Fin r, piv b ≠ c₀ := fun b h ↦ by
    have hc₀_mem : c₀ ∈ nonpiv := by rw [hc₀_eq]; exact Finset.mem_singleton_self c₀
    exact (Finset.mem_sdiff.mp hc₀_mem).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h⟩)
  have huniv : (Finset.univ : Finset (Fin (n.choose p))) =
      insert c₀ (Finset.univ.image piv) := by
    ext j; constructor
    · intro hj
      by_cases h : j ∈ Finset.univ.image piv
      · exact Finset.mem_insert_of_mem h
      · have hjnp : j ∈ nonpiv := Finset.mem_sdiff.mpr ⟨hj, h⟩
        rw [hc₀_eq, Finset.mem_singleton] at hjnp
        rw [hjnp]; exact Finset.mem_insert_self _ _
    · intro _; exact Finset.mem_univ _
  have hv_sol := solve_codim_one_of_pivot (F := ℚ) hn p r rows piv hpiv_inj c₀ hc₀_np huniv
    hdet_ne v (fun a ↦ (mem_essZeroSubspace hn p Z v).mp hv_mem (rows a) (hrowsZ a))
  have hz_sol := solve_codim_one_of_pivot (F := E) hn p r rows piv hpiv_inj c₀ hc₀_np huniv
    hdet_ne z (fun a ↦ hZ (rows a) (hrowsZ a))
  have hvc₀ : v c₀ ≠ 0 := by
    intro h0
    apply hv_ne; funext j
    have hj : j ∈ insert c₀ (Finset.univ.image piv) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact h0
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj'
      simp [hv_sol b, h0]
  have hzc₀ : z c₀ ≠ 0 := by
    intro h0
    apply hz; funext j
    have hj : j ∈ insert c₀ (Finset.univ.image piv) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact h0
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj'
      simp [hz_sol b, h0]
  let c : E := z c₀ / (v c₀ : E)
  have hc_ne : c ≠ 0 := div_ne_zero hzc₀ (Rat.cast_ne_zero.mpr hvc₀)
  have hz_eq : z = c • (algebraMap K E ∘ fun j ↦ (v j : K)) := by
    funext j
    have hj : j ∈ insert c₀ (Finset.univ.image piv) := huniv ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_ratCast, c]
      exact (div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hvc₀)).symm
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj'
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_ratCast, c]
      rw [hz_sol b, hv_sol b, Rat.cast_mul, Rat.cast_id]
      field_simp [Rat.cast_ne_zero.mpr hvc₀]
  rw [hz_eq, pluckerSubspace_smul hc_ne,
    pluckerSubspace_algebraMap (K := K) (E := K) (E' := E)]

end ZeroSubspace

/-! ### Combinatorial Sums, Subset Product Ratios, and Elementary Log Budgets -/

section CombinatorialBounds

theorem card_extIndex_mem {n p : ℕ} (hp1 : 1 ≤ p) (a : Fin n) :
    (Finset.univ.filter fun i : Fin (n.choose p) ↦ a ∈ (extEquiv n p i).val).card =
      (n - 1).choose (p - 1) := by
  classical
  have hbij : (Finset.univ.filter fun i : Fin (n.choose p) ↦ a ∈ (extEquiv n p i).val).card =
      ((Finset.univ.erase a).powersetCard (p - 1)).card := by
    refine Finset.card_bij (fun i _ ↦ (extEquiv n p i).val.erase a) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun t ht ↦ ?_)
    · have hm : a ∈ (extEquiv n p i).val := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_powersetCard, Finset.card_erase_of_mem hm, (extEquiv n p i).property]
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, rfl⟩
    · have hm₁ : a ∈ (extEquiv n p i₁).val := (Finset.mem_filter.mp hi₁).2
      have hm₂ : a ∈ (extEquiv n p i₂).val := (Finset.mem_filter.mp hi₂).2
      exact (extEquiv n p).injective (Subtype.ext (by
        rw [← Finset.insert_erase hm₁, ← Finset.insert_erase hm₂, heq]))
    · rw [Finset.mem_powersetCard] at ht
      have ha : a ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
      let i : Fin (n.choose p) := (extEquiv n p).symm
        ⟨insert a t, by rw [Finset.card_insert_of_notMem ha, ht.2]; omega⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i]⟩,
        by simp [i, Finset.erase_insert ha]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

theorem sum_extWeights_eq {n p : ℕ} (hp1 : 1 ≤ p) (f : Fin n → ℝ) :
    ∑ i : Fin (n.choose p), ∑ a ∈ (extEquiv n p i).val, f a =
      ((n - 1).choose (p - 1) : ℝ) * ∑ a : Fin n, f a := by
  classical
  calc ∑ i : Fin (n.choose p), ∑ a ∈ (extEquiv n p i).val, f a
      = ∑ i : Fin (n.choose p), ∑ a : Fin n, if a ∈ (extEquiv n p i).val then f a else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; congr 1; ext a; simp
    _ = ∑ a : Fin n, ∑ i : Fin (n.choose p), if a ∈ (extEquiv n p i).val then f a else 0 :=
        Finset.sum_comm
    _ = ∑ a : Fin n, ((n - 1).choose (p - 1) : ℝ) * f a := Finset.sum_congr rfl fun a _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_extIndex_mem hp1 a]
    _ = ((n - 1).choose (p - 1) : ℝ) * ∑ a : Fin n, f a := (Finset.mul_sum ..).symm

theorem log_factorial_le_mul : ∀ k : ℕ,
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (max 1 (k : ℝ))
  | 0 => by simp
  | k + 1 => by
    rw [max_eq_right (by exact_mod_cast Nat.succ_pos k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
      ← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (by exact_mod_cast Nat.factorial_le_pow (k + 1))

theorem subset_prod_ratio_le {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    {μ : Fin n → ℝ} (hμ_pos : ∀ j, 0 < μ j) (hμ_mono : Monotone μ)
    {s₀ s : Finset (Fin n)} (hs₀ : s₀ = Finset.univ.filter fun j : Fin n ↦ j.val < p)
    (hs_card : s.card = p) (hne : s ≠ s₀) :
    (∏ a ∈ s₀, μ a) / (∏ a ∈ s, μ a) ≤
      μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩ := by
  classical
  have hs₀_card : s₀.card = p := by
    rw [hs₀]
    have heq : Finset.univ.filter (fun j : Fin n ↦ j.val < p) =
        Finset.univ.image (fun a : Fin p ↦ (⟨a.val, by omega⟩ : Fin n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
    rw [heq, Finset.card_image_of_injective _
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard_eq : (s₀ \ s).card = (s \ s₀).card := by
    have h1 := Finset.card_sdiff_add_card_inter s₀ s
    have h2 := Finset.card_sdiff_add_card_inter s s₀; rw [Finset.inter_comm] at h2; omega
  have hk_pos : 1 ≤ (s₀ \ s).card := by
    by_contra h0
    have hcard0 : (s₀ \ s).card = 0 := by omega
    have hsub : s₀ ⊆ s := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hnum : ∏ a ∈ s₀, μ a = (∏ a ∈ s₀ \ s, μ a) * ∏ a ∈ s₀ ∩ s, μ a := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s₀ s), Finset.sdiff_union_inter]
  have hden : ∏ a ∈ s, μ a = (∏ a ∈ s \ s₀, μ a) * ∏ a ∈ s₀ ∩ s, μ a := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter s s₀),
      Finset.sdiff_union_inter]
  rw [hnum, hden, mul_div_mul_right _ _ (Finset.prod_pos fun a _ ↦ hμ_pos a).ne']
  have hle_num : ∏ a ∈ s₀ \ s, μ a ≤ μ ⟨p - 1, by omega⟩ ^ (s₀ \ s).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ ↦ (hμ_pos a).le) fun a ha ↦ by
      have ha0 := (Finset.mem_sdiff.mp ha).1; rw [hs₀, Finset.mem_filter] at ha0
      exact hμ_mono (Fin.le_def.mpr (by dsimp; omega))
  have hge_den : μ ⟨p, hpn⟩ ^ (s₀ \ s).card ≤ ∏ a ∈ s \ s₀, μ a := by
    rw [hcard_eq, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ (hμ_pos _).le) fun a ha ↦ by
      have ha0 := (Finset.mem_sdiff.mp ha).2; rw [hs₀, Finset.mem_filter] at ha0
      have : ¬ a.val < p := by simpa using ha0
      exact hμ_mono (Fin.le_def.mpr (by dsimp; omega))
  have hr1 : μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩ ≤ 1 :=
    (div_le_one (hμ_pos _)).mpr (hμ_mono (Fin.le_def.mpr (by dsimp; omega)))
  calc (∏ a ∈ s₀ \ s, μ a) / (∏ a ∈ s \ s₀, μ a)
      ≤ (μ ⟨p - 1, by omega⟩ ^ (s₀ \ s).card) / (μ ⟨p, hpn⟩ ^ (s₀ \ s).card) :=
        div_le_div₀ (pow_nonneg (hμ_pos _).le _) hle_num (pow_pos (hμ_pos _) _) hge_den
    _ = (μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩) ^ (s₀ \ s).card := (div_pow ..).symm
    _ ≤ (μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩) ^ 1 :=
        pow_le_pow_of_le_one (div_nonneg (hμ_pos _).le (hμ_pos _).le) hr1 hk_pos
    _ = μ ⟨p - 1, by omega⟩ / μ ⟨p, hpn⟩ := pow_one _

/-- Bundles the five elementary log-constant budgets needed in `exists_plucker_dual_gap`. -/
theorem essExt_log_budgets {n p : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n)
    {T : ℝ} (hT : 1024 * (n : ℝ) ^ 6 * (4 : ℝ) ^ n ≤ T) :
    let N := n.choose p
    let m1 := (n - 1).choose (p - 1)
    let logCstep := Real.log ((N - 1).factorial : ℝ) +
      ((N - 1 : ℕ) : ℝ) * (Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ))
    Real.log (5 / 4 : ℝ) < (13 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T ∧
    Real.log (N : ℝ) ≤ (1 / 2 : ℝ) * T ∧
    Real.log (N.factorial : ℝ) +
      (N : ℝ) * (Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ)) +
      ((n ^ 2 * m1 : ℕ) : ℝ) * Real.log 32 ≤ (1 / 2 : ℝ) * T ∧
    (N : ℝ) * logCstep + ((N - 1 : ℕ) : ℝ) * (((n ^ 2 * m1 : ℕ) : ℝ) * Real.log 32) ≤
      (5 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T ∧
    Real.log (N : ℝ) + (Real.log (N : ℝ) + Real.log (N.factorial : ℝ)) +
      (((n + 1) * N : ℕ) : ℝ) * Real.log (N : ℝ) + logCstep +
      (Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ)) +
      ((n ^ 2 * m1 : ℕ) : ℝ) * Real.log 32 ≤
      (5 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T := by
  intro N m1 logCstep
  have hN2 : 2 ≤ N := two_le_choose hp1 hpn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hpnr : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn.le
  have h2le4 : (2 : ℝ) ^ n ≤ (4 : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2sq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hN_le2 : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.choose_le_two_pow n p
  have hNm1_le2 : ((N - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n :=
    (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ)).trans hN_le2
  have hm1_le2 : (m1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.choose_le_two_pow (n - 1) (p - 1)).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1))
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_log (by norm_num)
    (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq (Real.log_exp 1)
  have hlogN : Real.log (N : ℝ) ≤ (n : ℝ) :=
    ((Real.log_le_log (by positivity) hN_le2).trans_eq (Real.log_pow 2 n)).trans
      ((mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hlogNf : Real.log (N.factorial : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n :=
    ((log_factorial_le_mul N).trans_eq (by rw [max_eq_right hN1])).trans
      ((mul_le_mul hN_le2 hlogN (Real.log_nonneg hN1) (by positivity)).trans_eq (mul_comm _ _))
  have hlog54 : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hlog32 : Real.log (32 : ℝ) ≤ 5 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith only [hlog2]
  have hlogpf : Real.log (p.factorial : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hp1r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    exact ((log_factorial_le_mul p).trans_eq (by rw [max_eq_right hp1r])).trans
      ((mul_le_mul hpnr ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
        (Real.log_nonneg hp1r) (by positivity)).trans_eq (sq _).symm)
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    simpa [pow_one] using pow_le_pow_right₀ hn1 (by omega : 1 ≤ 2)
  have hp_term :
      Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul hpnr (by linarith only [hlog54] : Real.log (5 / 4 : ℝ) ≤ 1)
      (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [hlogpf, h1, hn_sq]
  have hp_nn : 0 ≤ Real.log (p.factorial : ℝ) + (p : ℝ) * Real.log (5 / 4 : ℝ) :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos p))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
  have hn2n : (n : ℝ) * (2 : ℝ) ^ n ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_right hn_sq (by positivity)
  have hCstep_le : logCstep ≤ 3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    have h0 := (Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (by exact_mod_cast Nat.factorial_le (Nat.sub_le N 1))).trans hlogNf
    have h1 := mul_le_mul hNm1_le2 hp_term hp_nn (by positivity)
    dsimp only [logCstep]; linarith only [h0, hn2n, h1]
  have hCstep_nn : 0 ≤ logCstep :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast Nat.factorial_pos _))
      (mul_nonneg (Nat.cast_nonneg _) hp_nn)
  have hm32 : ((n ^ 2 * m1 : ℕ) : ℝ) * Real.log 32 ≤ 5 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
    rw [Nat.cast_mul, Nat.cast_pow]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hm1_le2 (by positivity : 0 ≤ (n : ℝ) ^ 2))
      hlog32 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [h1]
  have hden_pos : 0 < 16 * ((n - 1 : ℕ) : ℝ) ^ 2 :=
    mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
  have hsq : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) 2
  have h16_bd : 16 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n ≤ (5 : ℝ) / (16 * ((n - 1 : ℕ) : ℝ) ^ 2) * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    have h46 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn1 (by omega : 4 ≤ 6))
      (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
    have h1 := mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ 256 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n)
    linarith only [h1, h46, show (0 : ℝ) ≤ (n : ℝ) ^ 6 * (4 : ℝ) ^ n by positivity, hT,
      show 16 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * (16 * ((n - 1 : ℕ) : ℝ) ^ 2) =
        256 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * ((n - 1 : ℕ) : ℝ) ^ 2 by ring,
      show 256 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n * (n : ℝ) ^ 2 =
        256 * ((n : ℝ) ^ 4 * (4 : ℝ) ^ n) by ring]
  have hhalf_bd : 8 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * T := by
    have h1 := mul_le_mul (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 6)) h2le4 (by positivity)
      (by positivity)
    linarith only [h1, show (0 : ℝ) ≤ (n : ℝ) ^ 6 * (4 : ℝ) ^ n by positivity, hT]
  have hlogN_sq : Real.log (N : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n :=
    (hlogN.trans hn_sq).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hnn4 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (4 : ℝ) ^ n := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
    have h4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 * (4 : ℝ) ^ n :=
      (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 6)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    have h1a := mul_le_mul hlog54 (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16))
      (by positivity) (by norm_num)
    linarith only [h1a, h4, hT, show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]
  · have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by positivity
    linarith only [hlogN_sq, hhalf_bd, hnn2]
  · linarith only [hlogNf, hn2n, mul_le_mul hN_le2 hp_term hp_nn (by positivity), hm32, hhalf_bd]
  · have h3 : (2 : ℝ) ^ n * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n) = (n : ℝ) ^ 2 * (4 : ℝ) ^ n := by
      rw [← h2sq]; ring
    linarith only [mul_le_mul hN_le2 hCstep_le hCstep_nn (by positivity),
      mul_le_mul hNm1_le2 hm32 (by positivity) (by positivity), h16_bd, h3, hnn4,
      show (2 : ℝ) ^ n * (3 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
        3 * ((2 : ℝ) ^ n * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)) by ring,
      show (2 : ℝ) ^ n * (5 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n) =
        5 * ((2 : ℝ) ^ n * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)) by ring]
  · have h1a := mul_le_mul (mul_le_mul (by linarith only [hn1] : (n : ℝ) + 1 ≤ 2 * (n : ℝ))
      hN_le2 (Nat.cast_nonneg _) (by positivity)) hlogN (Real.log_nonneg hN1) (by positivity)
    have h1 : (((n + 1) * N : ℕ) : ℝ) * Real.log (N : ℝ) ≤ 2 * (n : ℝ) ^ 2 * (2 : ℝ) ^ n := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]; linarith only [h1a]
    have h4 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
      (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ (2 : ℝ) ^ n)
    have h24 := mul_le_mul_of_nonneg_left h2le4 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    linarith only [hlogN_sq, hlogNf, hn2n, h1, hCstep_le, hp_term, h4, hm32, h24, h16_bd, hnn4]
end CombinatorialBounds
end TauCeti
