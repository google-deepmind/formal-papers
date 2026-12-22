/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.SimpleRing.PurelyInfinite

import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing

/-!
# Elementary-Diagonal Generation of General Linear Groups over Purely Infinite Simple Rings

For any unital purely infinite simple ring `R` and any matrix size `n ≥ 2`, every invertible matrix
`A ∈ GL (Fin n) R` decomposes under standard Lean axioms as the product of an elementary matrix in
`TauCeti.elementarySubgroup (Fin n) R` and a `1 × 1`-stabilized unit matrix
`stabilizeGL R (1 ≤ n) (scalar (Fin 1) u)` (`u ∈ Rˣ`). In particular, `R` is a `GE`-ring
(`Ring.IsGERing R`) and the `1 × 1` unit stabilization homomorphism
`TauCeti.AlgebraicK1.ofUnits R : Rˣ →* K₁(R)` is surjective.

## Main results

- `PaperLib.Ring.IsPurelyInfiniteSimple.exists_mem_elementarySubgroup_mul_stabilizeGL`: canonical
  factorization `A = E * stabilizeGL R _ (scalar (Fin 1) u)` in `GL (Fin n) R` for `n ≥ 2`.
- `PaperLib.Ring.IsPurelyInfiniteSimple.isGERing`: every purely infinite simple ring is a
  `GE`-ring (Ara–Goodearl–Pardo 2002, Theorem 2.4, first part).
- `PaperLib.Ring.IsPurelyInfiniteSimple.surjective_ofUnits`: surjectivity of
  `TauCeti.AlgebraicK1.ofUnits R` for purely infinite simple rings.

## References

- P. Ara, K. R. Goodearl, and E. Pardo, *$K_0$ of purely infinite simple regular rings*,
  $K$-Theory **26** (2002), no. 1, 69–100, doi:10.1023/A:1016358107918, Theorem 2.4.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Matrix Ring

namespace PaperLib.Ring

universe u

section ElementaryReduction

private theorem mul_transvectionUnit_left_apply {n : ℕ} {R : Type u} [Ring R] {i j : Fin n}
    (hij : i ≠ j) (c : R) (A : GL (Fin n) R) (a b : Fin n) :
    ((TauCeti.transvectionUnit hij c * A : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      if a = i then A a b + c * A j b else A a b := by
  rw [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_mul,
    Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      rw [Matrix.single_apply_of_col_ne _ _ hkj.symm, zero_mul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [ite_eq_right ha]
    have h0 : ∑ k : Fin n, Matrix.single i j c a k * A k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [Matrix.single_apply_of_row_ne (Ne.symm ha), zero_mul]
    rw [h0, add_zero]

private theorem mul_transvectionUnit_right_apply {n : ℕ} {R : Type u} [Ring R] {i j : Fin n}
    (hij : i ≠ j) (c : R) (A : GL (Fin n) R) (a b : Fin n) :
    ((A * TauCeti.transvectionUnit hij c : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) a b =
      if b = j then A a j + A a i * c else A a b := by
  rw [Units.val_mul, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_add,
    Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
  by_cases hb : b = j
  · subst hb
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [Matrix.single_apply_of_row_ne hki.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right hb]
    have h0 : ∑ k : Fin n, A a k * Matrix.single i j c k b = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), mul_zero]
    rw [h0, add_zero]

private theorem diagGL_conj_transvectionUnit {n : ℕ} {R : Type u} [Ring R] {i j : Fin n}
    (hij : i ≠ j) (t : Fin n → Rˣ) (c : R) :
    GeneralLinearGroup.diagonal t * TauCeti.transvectionUnit hij c *
        (GeneralLinearGroup.diagonal t)⁻¹ =
      TauCeti.transvectionUnit hij ((t i : R) * c * ↑(t j)⁻¹) := by
  refine Units.ext (Matrix.ext fun a b ↦ ?_)
  rw [Units.val_mul, Units.val_mul, ← map_inv GeneralLinearGroup.diagonal t,
    GeneralLinearGroup.coe_diagonal_apply, GeneralLinearGroup.coe_diagonal_apply,
    TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  simp only [Pi.inv_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    have hne : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)
    simp [hne]
  · by_cases haij : i = a ∧ j = b
    · rcases haij with ⟨rfl, rfl⟩
      simp [hij, mul_assoc]
    · simp [hab, haij]

private theorem diagGL_conj_mem_elementarySubgroup {n : ℕ} {R : Type u} [Ring R]
    (t : Fin n → Rˣ) {E : GL (Fin n) R} (hE : E ∈ TauCeti.elementarySubgroup (Fin n) R) :
    GeneralLinearGroup.diagonal t * E * (GeneralLinearGroup.diagonal t)⁻¹ ∈
      TauCeti.elementarySubgroup (Fin n) R := by
  have hle : TauCeti.elementarySubgroup (Fin n) R ≤
      (TauCeti.elementarySubgroup (Fin n) R).comap
        (MulAut.conj (GeneralLinearGroup.diagonal t)).toMonoidHom := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    rw [Subgroup.mem_comap]
    change GeneralLinearGroup.diagonal t * TauCeti.transvectionUnit hij c *
      (GeneralLinearGroup.diagonal t)⁻¹ ∈ _
    rw [diagGL_conj_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij _
  exact hle hE

private theorem exists_right_transvection_last_ne_zero {m : ℕ} {R : Type u} [Ring R]
    [Nontrivial R] (A : GL (Fin (m + 2)) R) :
    ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      ((A * F : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
        (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 0 := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  by_cases h0 : A last last ≠ 0
  · exact ⟨1, one_mem _, by simpa using h0⟩
  · push Not at h0
    have hex : ∃ j : Fin (m + 2), A last j ≠ 0 := by
      by_contra hall
      push Not at hall
      have hmul : ((A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) *
          ((A⁻¹ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R)) last last = 1 := by
        simp
      rw [Matrix.mul_apply, Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_mul]] at hmul
      exact zero_ne_one hmul
    obtain ⟨j, hj⟩ := hex
    have hj_ne : j ≠ last := fun heq ↦ hj (heq ▸ h0)
    refine ⟨TauCeti.transvectionUnit hj_ne 1,
      TauCeti.transvectionUnit_mem_elementarySubgroup hj_ne 1, ?_⟩
    rw [mul_transvectionUnit_right_apply, ite_eq_left rfl, h0, zero_add, mul_one]
    exact hj

private theorem clear_row_last_of_idempotent_ann {m : ℕ} {R : Type u} [Ring R]
    (A : GL (Fin (m + 2)) R) (c y z : R)
    (hc : A (Fin.last (m + 1)) (Fin.last (m + 1)) = c)
    (hann : ∀ j : Fin (m + 2), j ≠ Fin.last (m + 1) →
      (1 - c * z * y) * A (Fin.last (m + 1)) j = 0) :
    ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (A * F) (Fin.last (m + 1)) (Fin.last (m + 1)) = c ∧
        ∀ j : Fin (m + 2), j ≠ Fin.last (m + 1) → (A * F) (Fin.last (m + 1)) j = 0 := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  have step : ∀ k : ℕ, k ≤ m + 1 → ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (A * F) last last = c ∧
        (∀ j : Fin (m + 2), (j : ℕ) < k → (A * F) last j = 0) ∧
        (∀ j : Fin (m + 2), k ≤ (j : ℕ) → j ≠ last → (A * F) last j = A last j) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, one_mem _, by simpa using hc, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
        fun j _ _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨F, hF, hF_last, hF_lt, hF_ge⟩ := ih (Nat.le_of_succ_le hk)
      let jdx : Fin (m + 2) := ⟨k, by omega⟩
      have hlast_ne : last ≠ jdx := Fin.ne_of_val_ne (by
        simp only [last, jdx, Fin.val_last]
        omega)
      let d : R := -(z * y * (A * F) last jdx)
      let t := TauCeti.transvectionUnit hlast_ne d
      refine ⟨F * t, mul_mem hF (TauCeti.transvectionUnit_mem_elementarySubgroup hlast_ne d),
        ?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_transvectionUnit_right_apply, ite_eq_right hlast_ne]
        exact hF_last
      · intro j hj
        rw [← mul_assoc, mul_transvectionUnit_right_apply]
        by_cases hjj : j = jdx
        · subst hjj
          rw [ite_eq_left rfl, hF_last]
          dsimp only [d]
          rw [hF_ge jdx (le_refl k) hlast_ne.symm]
          have hsub : A last jdx + c * -(z * y * A last jdx) =
              (1 - c * z * y) * A last jdx := by
            noncomm_ring
          rw [hsub]
          exact hann jdx hlast_ne.symm
        · rw [ite_eq_right hjj]
          have hjk : (j : ℕ) < k := by
            have hne : (j : ℕ) ≠ k := fun h ↦ hjj (Fin.ext h)
            omega
          exact hF_lt j hjk
      · intro j hjk hj_last
        have hjj : j ≠ jdx := Fin.ne_of_val_ne (by
          simp only [jdx]
          omega)
        rw [← mul_assoc, mul_transvectionUnit_right_apply, ite_eq_right hjj]
        exact hF_ge j (Nat.le_of_succ_le hjk) hj_last
  obtain ⟨F, hF, hF_last, hF_lt, _⟩ := step (m + 1) le_rfl
  refine ⟨F, hF, hF_last, fun j hj ↦ hF_lt j ?_⟩
  have hne : (j : ℕ) ≠ m + 1 := fun hv ↦ hj (Fin.ext hv)
  have hlt : (j : ℕ) < m + 2 := j.isLt
  omega

private theorem exists_elementary_mul_last_eq_one {m : ℕ} {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) (A : GL (Fin (m + 2)) R) :
    ∃ E ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
        (E * A * F) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
  have := h.nontrivial
  let last : Fin (m + 2) := Fin.last (m + 1)
  let z₀ : Fin (m + 2) := 0
  have hz₀_ne : z₀ ≠ last := Fin.ne_of_val_ne (by simp [z₀, last])
  obtain ⟨F₀, hF₀, hc0⟩ := exists_right_transvection_last_ne_zero A
  let A₁ : GL (Fin (m + 2)) R := A * F₀
  let c : R := A₁ last last
  obtain ⟨yc, zc, -⟩ := h.exists_mul_mul_eq_one c hc0
  let e : R := c * zc * yc
  by_cases hex : ∃ j : Fin (m + 2), j ≠ last ∧ (1 - e) * A₁ last j ≠ 0
  · obtain ⟨j, hj_ne, hne0⟩ := hex
    obtain ⟨u, v, huv⟩ := h.exists_mul_mul_eq_one ((1 - e) * A₁ last j) hne0
    let w : R := u * (1 - e)
    have hwv : w * A₁ last j * v = 1 := by
      simpa only [w, mul_assoc] using huv
    let F₁ := TauCeti.transvectionUnit hj_ne (v * (1 - w * c))
    have hF₁ : F₁ ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup hj_ne _
    let A₂ : GL (Fin (m + 2)) R := A₁ * F₁
    have hwA₂ : w * A₂ last last = 1 := by
      have hA₂ : A₂ last last = c + A₁ last j * (v * (1 - w * c)) := by
        dsimp only [A₂, F₁, c]
        rw [mul_transvectionUnit_right_apply, ite_eq_left rfl]
      rw [hA₂, mul_add]
      calc
        w * c + w * (A₁ last j * (v * (1 - w * c)))
            = w * c + (w * A₁ last j * v) * (1 - w * c) := by simp only [mul_assoc]
        _ = w * c + (1 - w * c) := by rw [hwv, one_mul]
        _ = 1 := add_sub_cancel _ _
    let E₁ := TauCeti.transvectionUnit hz₀_ne ((1 - A₂ z₀ last) * w)
    have hE₁ : E₁ ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup hz₀_ne _
    have hE₁_z₀ : (E₁ * A₂) z₀ last = 1 := by
      dsimp only [E₁]
      rw [mul_transvectionUnit_left_apply, ite_eq_left rfl, mul_assoc, hwA₂, mul_one,
        add_sub_cancel]
    let E₂ := TauCeti.transvectionUnit hz₀_ne.symm (1 - (E₁ * A₂) last last)
    have hE₂ : E₂ ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup hz₀_ne.symm _
    refine ⟨E₂ * E₁, mul_mem hE₂ hE₁, F₀ * F₁, mul_mem hF₀ hF₁, ?_⟩
    have hassoc : (E₂ * E₁) * A * (F₀ * F₁) = E₂ * (E₁ * A₂) := by
      dsimp only [A₂, A₁]
      group
    rw [hassoc]
    dsimp only [E₂]
    rw [mul_transvectionUnit_left_apply, ite_eq_left rfl, hE₁_z₀, mul_one, add_sub_cancel]
  · push Not at hex
    obtain ⟨F₁, hF₁, hA₂_last, hA₂_zero⟩ :=
      clear_row_last_of_idempotent_ann A₁ c yc zc rfl hex
    let A₂ : GL (Fin (m + 2)) R := A₁ * F₁
    have hcb : c * (A₂⁻¹ : GL (Fin (m + 2)) R) last last = 1 := by
      have hmul : ((A₂ : Matrix (Fin (m + 2)) (Fin (m + 2)) R) *
          ((A₂⁻¹ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R)) last last = 1 := by
        simp
      rw [Matrix.mul_apply, Finset.sum_eq_single last] at hmul
      · rwa [hA₂_last] at hmul
      · intro j _ hj_ne
        rw [hA₂_zero j hj_ne, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ last) hnot
    let b₀ : R := (A₂⁻¹ : GL (Fin (m + 2)) R) last last
    let t₁ := TauCeti.transvectionUnit hz₀_ne.symm b₀
    let t₂ := TauCeti.transvectionUnit hz₀_ne (1 - c)
    have ht₁ : t₁ ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup hz₀_ne.symm b₀
    have ht₂ : t₂ ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R :=
      TauCeti.transvectionUnit_mem_elementarySubgroup hz₀_ne (1 - c)
    refine ⟨1, one_mem _, F₀ * F₁ * t₁ * t₂,
      mul_mem (mul_mem (mul_mem hF₀ hF₁) ht₁) ht₂, ?_⟩
    have hassoc : (1 : GL (Fin (m + 2)) R) * A * (F₀ * F₁ * t₁ * t₂) = (A₂ * t₁) * t₂ := by
      dsimp only [A₂, A₁]
      group
    rw [hassoc]
    have ht₁_last : (A₂ * t₁) last last = c := by
      dsimp only [t₁]
      rw [mul_transvectionUnit_right_apply, ite_eq_right hz₀_ne.symm]
      exact hA₂_last
    have ht₁_z₀ : (A₂ * t₁) last z₀ = 1 := by
      dsimp only [t₁]
      rw [mul_transvectionUnit_right_apply, ite_eq_left rfl, hA₂_zero z₀ hz₀_ne, zero_add,
        hA₂_last]
      exact hcb
    dsimp only [t₂]
    rw [mul_transvectionUnit_right_apply, ite_eq_left rfl, ht₁_last, ht₁_z₀, one_mul,
      add_sub_cancel]

private theorem clear_col_last_of_eq_one {m : ℕ} {R : Type u} [Ring R]
    (M : GL (Fin (m + 2)) R) (h1 : M (Fin.last (m + 1)) (Fin.last (m + 1)) = 1) :
    ∃ E ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (E * M) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 ∧
        ∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → (E * M) i (Fin.last (m + 1)) = 0 := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  have step : ∀ k : ℕ, k ≤ m + 1 → ∃ E ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (E * M) last last = 1 ∧
        ∀ i : Fin (m + 2), (i : ℕ) < k → (E * M) i last = 0 := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨1, one_mem _, by simpa using h1, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨E, hE, hE_last, hE_col⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin (m + 2) := ⟨k, by omega⟩
      have hidx_ne : idx ≠ last := Fin.ne_of_val_ne (by
        simp only [idx, last, Fin.val_last]
        omega)
      let t := TauCeti.transvectionUnit hidx_ne (-((E * M) idx last))
      refine ⟨t * E, mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup hidx_ne _) hE,
        ?_, ?_⟩
      · rw [mul_assoc, mul_transvectionUnit_left_apply, ite_eq_right hidx_ne.symm]
        exact hE_last
      · intro i hi
        rw [mul_assoc, mul_transvectionUnit_left_apply]
        by_cases hii : i = idx
        · subst hii
          rw [ite_eq_left rfl, hE_last, mul_one, add_neg_cancel]
        · rw [ite_eq_right hii]
          have hik : (i : ℕ) < k := by
            have hne : (i : ℕ) ≠ k := fun h ↦ hii (Fin.ext h)
            omega
          exact hE_col i hik
  obtain ⟨E, hE, hE_last, hE_col⟩ := step (m + 1) le_rfl
  refine ⟨E, hE, hE_last, fun i hi ↦ hE_col i ?_⟩
  have hne : (i : ℕ) ≠ m + 1 := fun hv ↦ hi (Fin.ext hv)
  have hlt : (i : ℕ) < m + 2 := i.isLt
  omega

private theorem clear_row_last_of_eq_one {m : ℕ} {R : Type u} [Ring R]
    (M : GL (Fin (m + 2)) R) (h1 : M (Fin.last (m + 1)) (Fin.last (m + 1)) = 1)
    (hcol : ∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → M i (Fin.last (m + 1)) = 0) :
    ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (M * F) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 ∧
        (∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → (M * F) i (Fin.last (m + 1)) = 0) ∧
        (∀ j : Fin (m + 2), j ≠ Fin.last (m + 1) → (M * F) (Fin.last (m + 1)) j = 0) := by
  let last : Fin (m + 2) := Fin.last (m + 1)
  have step : ∀ k : ℕ, k ≤ m + 1 → ∃ F ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R,
      (M * F) last last = 1 ∧
        (∀ i : Fin (m + 2), i ≠ last → (M * F) i last = 0) ∧
        (∀ j : Fin (m + 2), (j : ℕ) < k → (M * F) last j = 0) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨1, one_mem _, by simpa using h1, fun i hi ↦ by simpa using hcol i hi,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨F, hF, hF_last, hF_col, hF_row⟩ := ih (Nat.le_of_succ_le hk)
      let jdx : Fin (m + 2) := ⟨k, by omega⟩
      have hlast_ne : last ≠ jdx := Fin.ne_of_val_ne (by
        simp only [jdx, last, Fin.val_last]
        omega)
      let t := TauCeti.transvectionUnit hlast_ne (-((M * F) last jdx))
      refine ⟨F * t, mul_mem hF (TauCeti.transvectionUnit_mem_elementarySubgroup hlast_ne _),
        ?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_transvectionUnit_right_apply, ite_eq_right hlast_ne]
        exact hF_last
      · intro i hi
        rw [← mul_assoc, mul_transvectionUnit_right_apply, ite_eq_right hlast_ne]
        exact hF_col i hi
      · intro j hj
        rw [← mul_assoc, mul_transvectionUnit_right_apply]
        by_cases hjj : j = jdx
        · subst hjj
          rw [ite_eq_left rfl, hF_last, one_mul, add_neg_cancel]
        · rw [ite_eq_right hjj]
          have hjk : (j : ℕ) < k := by
            have hne : (j : ℕ) ≠ k := fun h ↦ hjj (Fin.ext h)
            omega
          exact hF_row j hjk
  obtain ⟨F, hF, hF_last, hF_col, hF_row⟩ := step (m + 1) le_rfl
  refine ⟨F, hF, hF_last, hF_col, fun j hj ↦ hF_row j ?_⟩
  have hne : (j : ℕ) ≠ m + 1 := fun hv ↦ hj (Fin.ext hv)
  have hlt : (j : ℕ) < m + 2 := j.isLt
  omega

private theorem exists_stabilizeGL_of_bordered_last_one {m : ℕ} {R : Type u} [Ring R]
    (M : GL (Fin (m + 2)) R) (h1 : M (Fin.last (m + 1)) (Fin.last (m + 1)) = 1)
    (hcol : ∀ i : Fin (m + 2), i ≠ Fin.last (m + 1) → M i (Fin.last (m + 1)) = 0)
    (hrow : ∀ j : Fin (m + 2), j ≠ Fin.last (m + 1) → M (Fin.last (m + 1)) j = 0) :
    ∃ B : GL (Fin (m + 1)) R, M = TauCeti.stabilizeGL R (Nat.le_succ (m + 1)) B := by
  let Bmat : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun i j ↦ M (Fin.castSucc i) (Fin.castSucc j)
  let Binv : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun i j ↦ (M⁻¹ : GL (Fin (m + 2)) R) (Fin.castSucc i) (Fin.castSucc j)
  have hmul_val : Bmat * Binv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hMinv : ((M : Matrix (Fin (m + 2)) (Fin (m + 2)) R) *
        ((M⁻¹ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R))
        (Fin.castSucc i) (Fin.castSucc j) = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
        (Fin.castSucc i) (Fin.castSucc j) := by
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      hcol (Fin.castSucc i) (Fin.castSucc_lt_last i).ne, zero_mul, add_zero,
      Matrix.one_apply] at hMinv
    simpa [Bmat, Binv, Fin.castSucc_inj] using hMinv
  have hmul_inv : Binv * Bmat = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hMinv : (((M⁻¹ : GL (Fin (m + 2)) R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R) *
        (M : Matrix (Fin (m + 2)) (Fin (m + 2)) R))
        (Fin.castSucc i) (Fin.castSucc j) = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) R)
        (Fin.castSucc i) (Fin.castSucc j) := by
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc,
      hrow (Fin.castSucc j) (Fin.castSucc_lt_last j).ne, mul_zero, add_zero,
      Matrix.one_apply] at hMinv
    simpa [Bmat, Binv, Fin.castSucc_inj] using hMinv
  let B : GL (Fin (m + 1)) R := ⟨Bmat, Binv, hmul_val, hmul_inv⟩
  refine ⟨B, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [TauCeti.coe_stabilizeGL_apply]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      have hnot : ¬ ((Fin.last (m + 1) : ℕ) < m + 1 ∧ (Fin.last (m + 1) : ℕ) < m + 1) := by
        simp
      rw [dite_eq_right hnot, Matrix.one_apply_eq, h1]
    | cast j =>
      have hnot : ¬ ((Fin.last (m + 1) : ℕ) < m + 1 ∧ (Fin.castSucc j : ℕ) < m + 1) := by
        simp
      rw [dite_eq_right hnot, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne.symm,
        hrow (Fin.castSucc j) (Fin.castSucc_lt_last j).ne]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have hnot : ¬ ((Fin.castSucc i : ℕ) < m + 1 ∧ (Fin.last (m + 1) : ℕ) < m + 1) := by
        simp
      rw [dite_eq_right hnot, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne,
        hcol (Fin.castSucc i) (Fin.castSucc_lt_last i).ne]
    | cast j =>
      have hlt : (Fin.castSucc i : ℕ) < m + 1 ∧ (Fin.castSucc j : ℕ) < m + 1 :=
        ⟨i.isLt, j.isLt⟩
      rw [dite_eq_left hlt]
      rfl

private theorem stabilizeGL_scalar_eq_diagGL {n : ℕ} {R : Type u} [Ring R] (hn : 1 ≤ n)
    (u : Rˣ) :
    TauCeti.stabilizeGL R hn (Matrix.GeneralLinearGroup.scalar (Fin 1) u) =
      GeneralLinearGroup.diagonal (Pi.mulSingle ⟨0, hn⟩ u) := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [TauCeti.coe_stabilizeGL_apply, GeneralLinearGroup.coe_diagonal_apply_apply]
  by_cases hi : (i : ℕ) < 1
  · by_cases hj : (j : ℕ) < 1
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hi)
      have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      subst hi0 hj0
      simp [hi]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      have hnot : ¬ ((i : ℕ) < 1 ∧ (j : ℕ) < 1) := fun h ↦ hj h.2
      rw [dite_eq_right hnot, ite_eq_right hij, Matrix.one_apply_ne hij]
  · have hnot : ¬ ((i : ℕ) < 1 ∧ (j : ℕ) < 1) := fun h ↦ hi h.1
    rw [dite_eq_right hnot, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hi0 : i ≠ ⟨0, hn⟩ := fun h ↦ hi (by simp [h])
      rw [ite_eq_left rfl, ite_eq_left rfl, Pi.mulSingle_eq_of_ne hi0, Units.val_one]
    · rw [ite_eq_right hij, ite_eq_right hij]

private theorem gl_fin_one_eq_scalar {R : Type u} [Ring R] (B : GL (Fin 1) R) :
    ∃ u : Rˣ, B = Matrix.GeneralLinearGroup.scalar (Fin 1) u := by
  have hmul : B 0 0 * (B⁻¹ : GL (Fin 1) R) 0 0 = 1 := by
    have h1 : ((B : Matrix (Fin 1) (Fin 1) R) * ((B⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R))
        0 0 = 1 := by
      simp
    simpa [Matrix.mul_apply] using h1
  have hinv : (B⁻¹ : GL (Fin 1) R) 0 0 * B 0 0 = 1 := by
    have h1 : (((B⁻¹ : GL (Fin 1) R) : Matrix (Fin 1) (Fin 1) R) * (B : Matrix (Fin 1) (Fin 1) R))
        0 0 = 1 := by
      simp
    simpa [Matrix.mul_apply] using h1
  refine ⟨⟨B 0 0, (B⁻¹ : GL (Fin 1) R) 0 0, hmul, hinv⟩, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private theorem exists_mem_elementary_mul_stabilizeGL_aux {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) :
    ∀ (m : ℕ) (A : GL (Fin (m + 2)) R),
      ∃ E ∈ TauCeti.elementarySubgroup (Fin (m + 2)) R, ∃ u : Rˣ,
        A = E * TauCeti.stabilizeGL R (by omega : 1 ≤ m + 2)
          (Matrix.GeneralLinearGroup.scalar (Fin 1) u)
  | 0, A => by
    obtain ⟨E₀, hE₀, F₀, hF₀, h1⟩ := exists_elementary_mul_last_eq_one h A
    obtain ⟨E₁, hE₁, h1', hcol⟩ := clear_col_last_of_eq_one (E₀ * A * F₀) h1
    obtain ⟨F₁, hF₁, h1'', hcol', hrow'⟩ :=
      clear_row_last_of_eq_one (E₁ * (E₀ * A * F₀)) h1' hcol
    obtain ⟨B, hB⟩ := exists_stabilizeGL_of_bordered_last_one (E₁ * (E₀ * A * F₀) * F₁)
      h1'' hcol' hrow'
    obtain ⟨u, rfl⟩ := gl_fin_one_eq_scalar B
    let D : GL (Fin 2) R :=
      TauCeti.stabilizeGL R (Nat.le_succ 1) (Matrix.GeneralLinearGroup.scalar (Fin 1) u)
    have hD_diag : D = GeneralLinearGroup.diagonal (Pi.mulSingle ⟨0, by omega⟩ u) :=
      stabilizeGL_scalar_eq_diagGL (by omega) u
    have hconj : D * (F₀ * F₁)⁻¹ * D⁻¹ ∈ TauCeti.elementarySubgroup (Fin 2) R := by
      rw [hD_diag]
      exact diagGL_conj_mem_elementarySubgroup _ (inv_mem (mul_mem hF₀ hF₁))
    have hA_eq : A = (E₀⁻¹ * E₁⁻¹ * (D * (F₀ * F₁)⁻¹ * D⁻¹)) * D := by
      have hmid : E₁ * (E₀ * A * F₀) * F₁ = D := hB
      rw [← hmid]
      group
    exact ⟨_, mul_mem (mul_mem (inv_mem hE₀) (inv_mem hE₁)) hconj, u, hA_eq⟩
  | m + 1, A => by
    obtain ⟨E₀, hE₀, F₀, hF₀, h1⟩ := exists_elementary_mul_last_eq_one h A
    obtain ⟨E₁, hE₁, h1', hcol⟩ := clear_col_last_of_eq_one (E₀ * A * F₀) h1
    obtain ⟨F₁, hF₁, h1'', hcol', hrow'⟩ :=
      clear_row_last_of_eq_one (E₁ * (E₀ * A * F₀)) h1' hcol
    obtain ⟨B, hB⟩ := exists_stabilizeGL_of_bordered_last_one (E₁ * (E₀ * A * F₀) * F₁)
      h1'' hcol' hrow'
    obtain ⟨EB, hEB, u, rfl⟩ := exists_mem_elementary_mul_stabilizeGL_aux h m B
    have hstab_mul :
        TauCeti.stabilizeGL R (Nat.le_succ (m + 2))
            (EB * TauCeti.stabilizeGL R (by omega : 1 ≤ m + 2)
              (Matrix.GeneralLinearGroup.scalar (Fin 1) u)) =
          TauCeti.stabilizeGL R (Nat.le_succ (m + 2)) EB *
            TauCeti.stabilizeGL R (by omega : 1 ≤ m + 3)
              (Matrix.GeneralLinearGroup.scalar (Fin 1) u) := by
      rw [map_mul, TauCeti.stabilizeGL_stabilizeGL]
    rw [hstab_mul] at hB
    let ES : GL (Fin (m + 3)) R := TauCeti.stabilizeGL R (Nat.le_succ (m + 2)) EB
    have hES : ES ∈ TauCeti.elementarySubgroup (Fin (m + 3)) R :=
      TauCeti.map_stabilizeGL_elementarySubgroup_le (Nat.le_succ (m + 2)) ⟨EB, hEB, rfl⟩
    let D : GL (Fin (m + 3)) R :=
      TauCeti.stabilizeGL R (by omega : 1 ≤ m + 3)
        (Matrix.GeneralLinearGroup.scalar (Fin 1) u)
    have hD_diag : D = GeneralLinearGroup.diagonal (Pi.mulSingle ⟨0, by omega⟩ u) :=
      stabilizeGL_scalar_eq_diagGL (by omega) u
    have hconj : D * (F₀ * F₁)⁻¹ * D⁻¹ ∈ TauCeti.elementarySubgroup (Fin (m + 3)) R := by
      rw [hD_diag]
      exact diagGL_conj_mem_elementarySubgroup _ (inv_mem (mul_mem hF₀ hF₁))
    have hA_eq : A = (E₀⁻¹ * E₁⁻¹ * ES * (D * (F₀ * F₁)⁻¹ * D⁻¹)) * D := by
      have hmid : E₁ * (E₀ * A * F₀) * F₁ = ES * D := hB
      have h1 : E₀ * A * (F₀ * F₁) = E₁⁻¹ * (ES * D) := by
        calc
          E₀ * A * (F₀ * F₁) = E₁⁻¹ * (E₁ * (E₀ * A * F₀) * F₁) := by group
          _ = E₁⁻¹ * (ES * D) := by rw [hmid]
      calc
        A = E₀⁻¹ * (E₀ * A * (F₀ * F₁)) * (F₀ * F₁)⁻¹ := by group
        _ = E₀⁻¹ * (E₁⁻¹ * (ES * D)) * (F₀ * F₁)⁻¹ := by rw [h1]
        _ = (E₀⁻¹ * E₁⁻¹ * ES * (D * (F₀ * F₁)⁻¹ * D⁻¹)) * D := by group
    exact ⟨_, mul_mem (mul_mem (mul_mem (inv_mem hE₀) (inv_mem hE₁)) hES) hconj, u, hA_eq⟩

/-- Over a purely infinite simple unital ring `R`, every invertible matrix `A ∈ GL (Fin n) R` of
size `n ≥ 2` factors as an elementary matrix times the `1 × 1` stabilization of a unit of `R`. -/
theorem IsPurelyInfiniteSimple.exists_mem_elementarySubgroup_mul_stabilizeGL {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) {n : ℕ} (hn : 2 ≤ n) (A : GL (Fin n) R) :
    ∃ E ∈ TauCeti.elementarySubgroup (Fin n) R, ∃ u : Rˣ,
      A = E * TauCeti.stabilizeGL R (by omega : 1 ≤ n)
        (Matrix.GeneralLinearGroup.scalar (Fin 1) u) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  exact exists_mem_elementary_mul_stabilizeGL_aux h m A

/-- **Ara–Goodearl–Pardo Theorem (`GE`-ring part).** Every purely infinite simple unital ring `R`
is a `GE`-ring: for every `n ≥ 2`, `GL (Fin n) R` is generated by elementary transvections and
invertible diagonal matrices. -/
theorem IsPurelyInfiniteSimple.isGERing {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) : IsGERing R := by
  rw [isGERing_iff]
  intro n hn
  rw [eq_top_iff]
  intro A _
  obtain ⟨E, hE, u, rfl⟩ :=
    IsPurelyInfiniteSimple.exists_mem_elementarySubgroup_mul_stabilizeGL h hn A
  rw [stabilizeGL_scalar_eq_diagGL (by omega : 1 ≤ n) u]
  have hD : GeneralLinearGroup.diagonal (Pi.mulSingle ⟨0, by omega⟩ u) ∈
      TauCeti.diagonalTorus R n :=
    TauCeti.mem_diagonalTorus_iff_exists_diagGL.mpr ⟨_, rfl⟩
  exact mul_mem (Subgroup.mem_sup_left hE) (Subgroup.mem_sup_right hD)

/-- Over any purely infinite simple unital ring `R`, the `1 × 1` unit stabilization homomorphism
`TauCeti.AlgebraicK1.ofUnits R : Rˣ →* TauCeti.AlgebraicK1 R` is surjective. -/
theorem IsPurelyInfiniteSimple.surjective_ofUnits {R : Type u} [Ring R]
    (h : IsPurelyInfiniteSimple R) :
    Function.Surjective (TauCeti.AlgebraicK1.ofUnits R) := by
  intro x
  obtain ⟨n, A, rfl⟩ := TauCeti.AlgebraicK1.exists_mk x
  let k : ℕ := max n 2
  have hnk : n ≤ k := le_max_left n 2
  have hk2 : 2 ≤ k := le_max_right n 2
  obtain ⟨E, hE, u, hfac⟩ :=
    IsPurelyInfiniteSimple.exists_mem_elementarySubgroup_mul_stabilizeGL h hk2
      (TauCeti.stabilizeGL R hnk A)
  refine ⟨u, ?_⟩
  rw [TauCeti.AlgebraicK1.ofUnits_apply,
    ← TauCeti.AlgebraicK1.mk_stabilizeGL (by omega : 1 ≤ k),
    ← TauCeti.AlgebraicK1.mk_stabilizeGL hnk A, hfac, map_mul,
    TauCeti.AlgebraicK1.mk_eq_one_of_mem_elementarySubgroup hE, one_mul]

end ElementaryReduction

end PaperLib.Ring

end
