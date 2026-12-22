module

public import PaperLib.LinearAlgebra.Matrix.PowerSum.KatreGarge
public import PaperLib.LinearAlgebra.Matrix.PowerSum.RichmanTrace

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Richman's Trace Criterion and Seven-Power Matrix Decomposition

This module proves **Richman's theorem** (`Matrix.tfae_mem_powerSumAddSubmonoid_richman`,
`Matrix.mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring`) together with the explicit
seven-power decomposition (`Matrix.exists_fin_seven_pow_sum_of_mem_wittGhostSubring`):

For any commutative ring `R`, integers `2 ≤ k ≤ n`, and matrix `M : Matrix (Fin n) (Fin n) R`,
the following are equivalent:
1. `M` is a sum of `k`-th powers of matrices in `Matrix (Fin n) (Fin n) R`.
2. `M` is a sum of at most **seven** `k`-th powers in `Matrix (Fin n) (Fin n) R`.
3. For every prime `p ∣ k` with `e = k.factorization p`, `M.trace` lies in Richman's Witt ghost
   subring `Ring.wittGhostSubring p e R`.

## Main declarations

* `Matrix.exists_three_pow_sum_of_upperHessenberg`: upper-Hessenberg matrices with unit
  superdiagonal and trace `n` are sums of three `k`-th powers (`2 ≤ n`, `1 ≤ k`).
* `Matrix.exists_fin_seven_pow_sum_of_mem_wittGhostSubring`: explicit seven-power decomposition for
  `2 ≤ k ≤ n` whenever `M.trace ∈ ⋂_{p ∣ k} W(p, v_p(k), R)`.
* `Matrix.tfae_mem_powerSumAddSubmonoid_richman`,
  `Matrix.mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring`: Richman's three-way
  equivalence and trace characterization for general `2 ≤ k ≤ n`.

## References

* Rakesh Barai, Anuradha S. Garge, *Trace and discriminant criteria for a matrix to be a sum of
  sixth and eighth powers of matrices*, arXiv:2012.13855 (2020) (source licensed under CC BY
  4.0).
-/

public section

open BigOperators Finset Matrix

section HessenbergKrylov

private lemma conj_pow_eq_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (U V A : Matrix n n R) (hVU : V * U = 1) {k : ℕ} (hk : 1 ≤ k) :
    (U * A * V) ^ k = U * A ^ k * V := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      U * A ^ (j + 1) * V * (U * A * V)
        = U * A ^ (j + 1) * (V * U) * A * V := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ (j + 1) * A) * V := by
        rw [hVU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

private lemma upperHessenberg_pow_entry {R : Type*} [CommRing R] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0)
    (r : ℕ) :
    (∀ i j : Fin n, (i : ℕ) + r < (j : ℕ) → (H ^ r) i j = 0) ∧
      (∀ i j : Fin n, (j : ℕ) = (i : ℕ) + r → (H ^ r) i j = 1) := by
  induction r with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [pow_zero, Matrix.one_apply, ite_eq_right]
      intro hEq
      subst hEq
      omega
    · intro i j hij
      rw [pow_zero, Matrix.one_apply, ite_eq_left]
      exact Fin.ext (by omega)
  | succ r ih =>
    rcases ih with ⟨ih0, ih1⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases le_or_gt (l : ℕ) ((i : ℕ) + r) with hl | hl
      · rw [hupper l j (by omega), mul_zero]
      · rw [ih0 i l hl, zero_mul]
    · intro i j hij
      have hl_lt : (i : ℕ) + r < n := by omega
      let l₀ : Fin n := ⟨(i : ℕ) + r, hl_lt⟩
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single l₀]
      · have hi1 : (H ^ r) i l₀ = 1 := ih1 i l₀ rfl
        have hj_eq : j = ⟨((i : ℕ) + r) + 1, by omega⟩ := Fin.ext (by omega)
        rw [hi1, one_mul, hj_eq]
        exact hsuper ((i : ℕ) + r) (by omega)
      · intro l _ hl_ne
        rcases lt_trichotomy (l : ℕ) ((i : ℕ) + r) with hlt | heq | hgt
        · rw [hupper l j (by omega), mul_zero]
        · exact absurd (Fin.ext heq) hl_ne
        · rw [ih0 i l hgt, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ l₀) hmem

private lemma exists_lowerUnitriangular_conj_upperHessenberg {R : Type*} [CommRing R] {n : ℕ}
    (hn : 1 ≤ n) (H : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0) :
    ∃ Q : Matrix (Fin n) (Fin n) R, IsUnit Q.det ∧
      (∀ i j : Fin n, (i : ℕ) + 1 < n →
        (Q * H * Q⁻¹) i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0) ∧
      (Q * H * Q⁻¹) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = H.trace := by
  let e₀ : Fin n := ⟨0, by omega⟩
  let Q : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ (H ^ (i : ℕ)) e₀ j
  have hQ_tri : Q.IsLowerTriangular := by
    intro i j hij
    have hlt : (e₀ : ℕ) + (i : ℕ) < (j : ℕ) := by simpa [e₀] using hij
    exact (upperHessenberg_pow_entry H hsuper hupper (i : ℕ)).1 e₀ j hlt
  have hQ_diag : ∀ i : Fin n, Q i i = 1 := by
    intro i
    exact (upperHessenberg_pow_entry H hsuper hupper (i : ℕ)).2 e₀ i (by simp [e₀])
  have hQ_det : IsUnit Q.det := by
    rw [Matrix.det_of_isLowerTriangular Q hQ_tri]
    have hprod : (∏ i : Fin n, Q i i) = 1 := by
      simp_rw [hQ_diag, Finset.prod_const_one]
    rw [hprod]
    exact isUnit_one
  refine ⟨Q, hQ_det, ?_, ?_⟩
  · intro i j hi
    have hQH : ∀ l : Fin n, (Q * H) i l = Q ⟨(i : ℕ) + 1, hi⟩ l := by
      intro l
      rw [Matrix.mul_apply]
      calc
        (∑ m : Fin n, Q i m * H m l)
          = ∑ m : Fin n, (H ^ (i : ℕ)) e₀ m * H m l := rfl
        _ = (H ^ ((i : ℕ) + 1)) e₀ l := by rw [← Matrix.mul_apply, ← pow_succ]
        _ = Q ⟨(i : ℕ) + 1, hi⟩ l := rfl
    calc
      (Q * H * Q⁻¹) i j = ∑ l : Fin n, (Q * H) i l * Q⁻¹ l j := by rw [Matrix.mul_apply]
      _ = ∑ l : Fin n, Q ⟨(i : ℕ) + 1, hi⟩ l * Q⁻¹ l j := by simp_rw [hQH]
      _ = (Q * Q⁻¹) ⟨(i : ℕ) + 1, hi⟩ j := by rw [Matrix.mul_apply]
      _ = (1 : Matrix (Fin n) (Fin n) R) ⟨(i : ℕ) + 1, hi⟩ j := by
        rw [Matrix.mul_nonsing_inv Q hQ_det]
      _ = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := by
        rw [Matrix.one_apply]
        by_cases hj : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left (Fin.ext (by dsimp only; omega)), ite_eq_left hj]
        · rw [ite_eq_right (fun h ↦ hj (congrArg Fin.val h).symm), ite_eq_right hj]
  · have htr_eq : (Q * H * Q⁻¹).trace = H.trace := by
      rw [Matrix.trace_mul_comm (Q * H) Q⁻¹, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_mul]
    rw [← htr_eq, Matrix.trace]
    let last : Fin n := ⟨n - 1, by omega⟩
    change _ = ∑ i : Fin n, Matrix.diag (Q * H * Q⁻¹) i
    rw [Finset.sum_eq_single last]
    · rfl
    · intro i _ hne
      have hi : (i : ℕ) + 1 < n := by
        have hlt := i.isLt
        by_contra hnot
        have hval : (i : ℕ) = n - 1 := by omega
        exact hne (Fin.ext hval)
      change (Q * H * Q⁻¹) i i = 0
      have hQH : ∀ l : Fin n, (Q * H) i l = Q ⟨(i : ℕ) + 1, hi⟩ l := by
        intro l
        rw [Matrix.mul_apply]
        calc
          (∑ m : Fin n, Q i m * H m l)
            = ∑ m : Fin n, (H ^ (i : ℕ)) e₀ m * H m l := rfl
          _ = (H ^ ((i : ℕ) + 1)) e₀ l := by rw [← Matrix.mul_apply, ← pow_succ]
          _ = Q ⟨(i : ℕ) + 1, hi⟩ l := rfl
      calc
        (Q * H * Q⁻¹) i i = ∑ l : Fin n, (Q * H) i l * Q⁻¹ l i := by rw [Matrix.mul_apply]
        _ = ∑ l : Fin n, Q ⟨(i : ℕ) + 1, hi⟩ l * Q⁻¹ l i := by simp_rw [hQH]
        _ = (Q * Q⁻¹) ⟨(i : ℕ) + 1, hi⟩ i := by rw [Matrix.mul_apply]
        _ = (1 : Matrix (Fin n) (Fin n) R) ⟨(i : ℕ) + 1, hi⟩ i := by
          rw [Matrix.mul_nonsing_inv Q hQ_det]
        _ = 0 := by
          rw [Matrix.one_apply, ite_eq_right]
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
    · intro hmem
      exact absurd (Finset.mem_univ last) hmem

end HessenbergKrylov

section SevenPowerDecomp

private lemma mul_eq_self_of_row_decomp {R : Type*} [CommRing R] {n : ℕ}
    (E : Matrix (Fin n) (Fin n) R) (I : Finset (Fin n))
    (h1 : ∀ i ∈ I, E i i = 1)
    (h0 : ∀ i ∉ I, ∀ j : Fin n, E i j = 0)
    (hoff : ∀ i ∈ I, ∀ j : Fin n, i ≠ j → E i j ≠ 0 → j ∉ I) :
    E * E = E := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ I
  · rw [Finset.sum_eq_single i]
    · rw [h1 i hi, one_mul]
    · intro l _ hli
      by_cases hl : l ∈ I
      · by_contra hne
        have hEil : E i l ≠ 0 := fun h ↦ hne (by rw [h, zero_mul])
        exact hoff i hi l hli.symm hEil hl
      · rw [h0 l hl j, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  · rw [h0 i hi j]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [h0 i hi l, zero_mul]

private lemma upperHessenberg_trace_zero_add_one_eq_three_idemp {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) R)
    (hrows : ∀ i j : Fin n, (i : ℕ) + 1 < n → C i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0)
    (hlast : C ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    ∃ E₁ E₂ E₃ : Matrix (Fin n) (Fin n) R,
      E₁ * E₁ = E₁ ∧ E₂ * E₂ = E₂ ∧ E₃ * E₃ = E₃ ∧ C + 1 = E₁ + E₂ + E₃ := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let I₁ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ (i : ℕ) % 2 = 0
  let I₂ : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ (i : ℕ) % 2 = 1
  let I₃ : Finset (Fin n) := {last}
  let E₁ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i ∈ I₁ then if j = i ∨ (j : ℕ) = (i : ℕ) + 1 then 1 else 0 else 0
  let E₂ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i ∈ I₂ then if j = i ∨ (j : ℕ) = (i : ℕ) + 1 then 1 else 0 else 0
  let E₃ : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j ↦ if i = last then if j = last then 1 else C last j else 0
  have hE₁_idem : E₁ * E₁ = E₁ := by
    refine mul_eq_self_of_row_decomp E₁ I₁ ?_ ?_ ?_
    · intro i hi
      simp [E₁, hi]
    · intro i hi j
      simp [E₁, hi]
    · intro i hi j hij hnz hj
      simp only [E₁, Matrix.of_apply, hi, ↓reduceIte] at hnz
      have hne0 : j = i ∨ (j : ℕ) = (i : ℕ) + 1 := by
        by_contra hnot
        rw [ite_eq_right hnot] at hnz
        exact hnz rfl
      rcases hne0 with rfl | hj1
      · exact hij rfl
      · have hjmod : (j : ℕ) % 2 = 0 := (Finset.mem_filter.mp hj).2.2
        have himod : (i : ℕ) % 2 = 0 := (Finset.mem_filter.mp hi).2.2
        omega
  have hE₂_idem : E₂ * E₂ = E₂ := by
    refine mul_eq_self_of_row_decomp E₂ I₂ ?_ ?_ ?_
    · intro i hi
      simp [E₂, hi]
    · intro i hi j
      simp [E₂, hi]
    · intro i hi j hij hnz hj
      simp only [E₂, Matrix.of_apply, hi, ↓reduceIte] at hnz
      have hne0 : j = i ∨ (j : ℕ) = (i : ℕ) + 1 := by
        by_contra hnot
        rw [ite_eq_right hnot] at hnz
        exact hnz rfl
      rcases hne0 with rfl | hj1
      · exact hij rfl
      · have hjmod : (j : ℕ) % 2 = 1 := (Finset.mem_filter.mp hj).2.2
        have himod : (i : ℕ) % 2 = 1 := (Finset.mem_filter.mp hi).2.2
        omega
  have hE₃_idem : E₃ * E₃ = E₃ := by
    refine mul_eq_self_of_row_decomp E₃ I₃ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simp [E₃]
    · intro i hi j
      rw [Finset.mem_singleton] at hi
      simp [E₃, hi]
    · intro i hi j hij hnz hj
      rw [Finset.mem_singleton] at hi hj
      subst hi hj
      exact hij rfl
  refine ⟨E₁, E₂, E₃, hE₁_idem, hE₂_idem, hE₃_idem, ?_⟩
  ext i j
  change C i j + (1 : Matrix (Fin n) (Fin n) R) i j = E₁ i j + E₂ i j + E₃ i j
  rw [Matrix.one_apply]
  by_cases hi_last : i = last
  · subst hi_last
    have hnot_lt : ¬ ((last : ℕ) + 1 < n) := by dsimp [last]; omega
    have hi1 : last ∉ I₁ := by simp [I₁, hnot_lt]
    have hi2 : last ∉ I₂ := by simp [I₂, hnot_lt]
    simp only [E₁, E₂, E₃, Matrix.of_apply, hi1, hi2, ↓reduceIte, zero_add]
    by_cases hj : j = last
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left rfl, hlast, zero_add]
    · rw [ite_eq_right (Ne.symm hj), ite_eq_right hj, add_zero]
  · have hi_lt : (i : ℕ) + 1 < n := by
      have := i.isLt
      by_contra hnot
      have hval : (i : ℕ) = n - 1 := by omega
      exact hi_last (Fin.ext hval)
    have hE3 : E₃ i j = 0 := by simp [E₃, hi_last]
    rw [hrows i j hi_lt, hE3, add_zero]
    rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hm | hm
    · have hi1 : i ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, hm⟩
      have hi2 : i ∉ I₂ := by
        simp [I₂, hm]
      simp only [E₁, E₂, Matrix.of_apply, hi1, hi2, ↓reduceIte, add_zero]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_right (by omega : (i : ℕ) ≠ (i : ℕ) + 1), zero_add,
          ite_eq_left (Or.inl rfl)]
      · rw [ite_eq_right hij, add_zero]
        by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left hj1, ite_eq_left (Or.inr hj1)]
        · rw [ite_eq_right hj1, ite_eq_right (fun h ↦ h.elim (fun h' ↦ hij h'.symm) hj1)]
    · have hi1 : i ∉ I₁ := by
        simp [I₁, hm]
      have hi2 : i ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt, hm⟩
      simp only [E₁, E₂, Matrix.of_apply, hi1, hi2, ↓reduceIte, zero_add]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ite_eq_right (by omega : (i : ℕ) ≠ (i : ℕ) + 1), zero_add,
          ite_eq_left (Or.inl rfl)]
      · rw [ite_eq_right hij, add_zero]
        by_cases hj1 : (j : ℕ) = (i : ℕ) + 1
        · rw [ite_eq_left hj1, ite_eq_left (Or.inr hj1)]
        · rw [ite_eq_right hj1, ite_eq_right (fun h ↦ h.elim (fun h' ↦ hij h'.symm) hj1)]

private lemma pow_eq_self_of_sq {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (E : Matrix n n R) (hEE : E * E = E) {k : ℕ} (hk : 1 ≤ k) :
    E ^ k = E := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, hEE]

private lemma upperHessenberg_trace_add_three_pow_sum {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), A ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = 0)
    (htr : A.trace = (n : R)) :
    ∃ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) R, A = X₁ ^ k + X₂ ^ k + X₃ ^ k := by
  let H : Matrix (Fin n) (Fin n) R := A - 1
  have hH_super : ∀ (i : ℕ) (hi : i + 1 < n), H ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 := by
    intro i hi
    have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    change A ⟨i, by omega⟩ ⟨i + 1, hi⟩ -
        (1 : Matrix (Fin n) (Fin n) R) ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1
    rw [Matrix.one_apply, ite_eq_right hne, sub_zero]
    exact hsuper i hi
  have hH_upper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → H i j = 0 := by
    intro i j hij
    change A i j - (1 : Matrix (Fin n) (Fin n) R) i j = 0
    rw [Matrix.one_apply, ite_eq_right (fun h ↦ by subst h; omega), sub_zero, hupper i j hij]
  have hH_tr : H.trace = 0 := by
    rw [Matrix.trace_sub, htr, Matrix.trace_one, Fintype.card_fin, sub_self]
  obtain ⟨Q, hQ_det, hQ_rows, hQ_last⟩ :=
    exists_lowerUnitriangular_conj_upperHessenberg (by omega : 1 ≤ n) H hH_super hH_upper
  rw [hH_tr] at hQ_last
  obtain ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, hsum⟩ :=
    upperHessenberg_trace_zero_add_one_eq_three_idemp hn (Q * H * Q⁻¹) hQ_rows hQ_last
  refine ⟨Q⁻¹ * E₁ * Q, Q⁻¹ * E₂ * Q, Q⁻¹ * E₃ * Q, ?_⟩
  have hVU : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_det
  have hUV : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_det
  rw [conj_pow_eq_of_mul_eq_one Q⁻¹ Q E₁ hVU hk, pow_eq_self_of_sq E₁ hE₁ hk,
    conj_pow_eq_of_mul_eq_one Q⁻¹ Q E₂ hVU hk, pow_eq_self_of_sq E₂ hE₂ hk,
    conj_pow_eq_of_mul_eq_one Q⁻¹ Q E₃ hVU hk, pow_eq_self_of_sq E₃ hE₃ hk]
  have hconj : Q⁻¹ * (Q * H * Q⁻¹ + 1) * Q = A := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUV]
    have hmul : Q⁻¹ * (Q * H * Q⁻¹) * Q = H := by
      calc
        Q⁻¹ * (Q * H * Q⁻¹) * Q
          = (Q⁻¹ * Q) * H * (Q⁻¹ * Q) := by simp only [Matrix.mul_assoc]
        _ = H := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
    dsimp [H]
    abel
  rw [← hconj, hsum]
  simp only [Matrix.mul_add, Matrix.add_mul]

namespace Matrix

/-- **Richman's seven-power decomposition**: for any commutative ring `R`, integers `2 ≤ k ≤ n`,
and matrix `M : Matrix (Fin n) (Fin n) R` whose trace belongs to `Ring.wittGhostSubring p
(k.factorization p) R` for every prime `p ∣ k`, `M` is a sum of **seven** `k`-th powers in
`Matrix (Fin n) (Fin n) R`. -/
theorem exists_fin_seven_pow_sum_of_mem_wittGhostSubring {R : Type*} [CommRing R] {n k : ℕ}
    (hnk : k ≤ n) (hk : 2 ≤ k) (M : Matrix (Fin n) (Fin n) R)
    (hc : ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
      have : Fact p.Prime := ⟨hp⟩
      M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R) :
    ∃ A : Fin 7 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 7, A i ^ k := by
  have hn : 2 ≤ n := le_trans hk hnk
  have hc_sub : ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
      have : Fact p.Prime := ⟨hp⟩
      M.trace - (2 * n : R) ∈ Ring.wittGhostSubring p (k.factorization p) R := by
    intro p hp hpk
    let _ : Fact p.Prime := ⟨hp⟩
    refine sub_mem (hc p hp hpk) ?_
    have hcast : (2 * n : R) = ((2 * n : ℤ) : R) := by push_cast; rfl
    rw [hcast]
    exact Ring.intCast_mem_wittGhostSubring p (k.factorization p) (2 * n : ℤ)
  obtain ⟨CF, hCF⟩ := exists_companion_trace_pow_eq_of_mem_wittGhostSubring hk
    (M.trace - (2 * n : R)) hc_sub
  let C0 : Matrix (Fin n) (Fin n) R := embedBlock hnk CF
  let M' : Matrix (Fin n) (Fin n) R := M - C0 ^ k
  have hM'_tr : M'.trace = (2 * n : R) := by
    rw [Matrix.trace_sub]
    dsimp [C0]
    rw [embedBlock_pow hnk CF (by omega : 1 ≤ k), embedBlock_trace, hCF]
    ring
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦
    if (i : ℕ) + 1 < (j : ℕ) then 0
    else if (j : ℕ) = (i : ℕ) + 1 then 1
    else if i = j then 1
    else if (i : ℕ) = (j : ℕ) + 1 then M' i j - 1
    else M' i j
  let B : Matrix (Fin n) (Fin n) R := M' - A
  have hA_super : ∀ (i : ℕ) (hi : i + 1 < n), A ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 := by
    intro i hi
    simp [A]
  have hA_upper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = 0 := by
    intro i j hij
    simp [A, hij]
  have hA_tr : A.trace = (n : R) := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin n, Matrix.diag A i = 1 := by
      intro i
      change A i i = 1
      dsimp [A]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  have hB_super : ∀ (i : ℕ) (hi : i + 1 < n), Bᵀ ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1 := by
    intro i hi
    change M' ⟨i + 1, hi⟩ ⟨i, by omega⟩ - A ⟨i + 1, hi⟩ ⟨i, by omega⟩ = 1
    dsimp only [A, Matrix.of_apply]
    have hne : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne, ite_eq_left rfl]
    ring
  have hB_upper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → Bᵀ i j = 0 := by
    intro i j hij
    change M' j i - A j i = 0
    dsimp only [A, Matrix.of_apply]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (fun h ↦ by subst h; omega), ite_eq_right (by omega), sub_self]
  have hB_tr : Bᵀ.trace = (n : R) := by
    rw [Matrix.trace_transpose]
    dsimp [B]
    rw [Matrix.trace_sub, hM'_tr, hA_tr]
    ring
  obtain ⟨X₁, X₂, X₃, hX⟩ :=
    upperHessenberg_trace_add_three_pow_sum hn (by omega : 1 ≤ k) A hA_super hA_upper hA_tr
  obtain ⟨Y₁, Y₂, Y₃, hY⟩ :=
    upperHessenberg_trace_add_three_pow_sum hn (by omega : 1 ≤ k) Bᵀ hB_super hB_upper hB_tr
  refine ⟨![C0, X₁, X₂, X₃, Y₁ᵀ, Y₂ᵀ, Y₃ᵀ], ?_⟩
  have hB_eq : B = Y₁ᵀ ^ k + Y₂ᵀ ^ k + Y₃ᵀ ^ k := by
    have hT := congrArg Matrix.transpose hY
    rw [Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_add] at hT
    simpa [Matrix.transpose_pow] using hT
  have hM_sum : M = C0 ^ k + (A + B) := by
    dsimp [B, M']
    abel
  rw [hM_sum, hX, hB_eq]
  simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
  abel

/-- Any `n × n` upper-Hessenberg matrix (`2 ≤ n`) over a commutative ring `R` with unit
superdiagonal and trace `n` is a sum of three `k`-th powers (`1 ≤ k`). -/
theorem exists_three_pow_sum_of_upperHessenberg {R : Type*} [CommRing R] {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (A : Matrix (Fin n) (Fin n) R)
    (hsuper : ∀ (i : ℕ) (hi : i + 1 < n), A ⟨i, by omega⟩ ⟨i + 1, hi⟩ = 1)
    (hupper : ∀ i j : Fin n, (i : ℕ) + 1 < (j : ℕ) → A i j = 0)
    (htr : A.trace = (n : R)) :
    ∃ X₁ X₂ X₃ : Matrix (Fin n) (Fin n) R, A = X₁ ^ k + X₂ ^ k + X₃ ^ k :=
  upperHessenberg_trace_add_three_pow_sum hn hk A hsuper hupper htr

private lemma trace_mem_wittGhostSubring_of_mem_powerSumAddSubmonoid {R : Type*} [CommRing R]
    {n k p : ℕ} [Fact p.Prime] (M : Matrix (Fin n) (Fin n) R)
    (hM : M ∈ powerSumAddSubmonoid (Fin n) R k) :
    M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R := by
  rw [mem_powerSumAddSubmonoid_iff] at hM
  obtain ⟨l, rfl⟩ := hM
  have hpow : k = (k / p ^ k.factorization p) * p ^ k.factorization p := by
    rw [mul_comm, Nat.mul_div_cancel' (Nat.ordProj_dvd k p)]
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Matrix.trace_zero, zero_mem]
  | cons A l ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.trace_add]
    refine add_mem ?_ ih
    have htr : (A ^ k).trace =
        ((A ^ (k / p ^ k.factorization p)) ^ p ^ k.factorization p).trace := by
      rw [← pow_mul, ← hpow]
    rw [htr]
    exact trace_pow_prime_pow_mem_wittGhostSubring (k.factorization p) n _

/-- **Richman's theorem (general exponent)**: for any commutative ring `R`, integers `2 ≤ k ≤ n`,
and matrix `M : Matrix (Fin n) (Fin n) R`, the following are equivalent:
1. `M` is a sum of `k`-th powers in `Matrix (Fin n) (Fin n) R`.
2. `M` is a sum of **seven** `k`-th powers in `Matrix (Fin n) (Fin n) R`.
3. For every prime `p ∣ k`, `M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R`. -/
theorem tfae_mem_powerSumAddSubmonoid_richman {R : Type*} [CommRing R] {n k : ℕ}
    (hnk : k ≤ n) (hk : 2 ≤ k) (M : Matrix (Fin n) (Fin n) R) :
    [M ∈ powerSumAddSubmonoid (Fin n) R k,
     ∃ A : Fin 7 → Matrix (Fin n) (Fin n) R, M = ∑ i : Fin 7, A i ^ k,
     ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
       have : Fact p.Prime := ⟨hp⟩
       M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R].TFAE := by
  tfae_have 2 → 1 := by
    rintro ⟨A, rfl⟩
    exact AddSubmonoid.sum_mem _ fun i _ ↦ pow_mem_powerSumAddSubmonoid k (A i)
  tfae_have 3 → 2 := fun hc ↦ exists_fin_seven_pow_sum_of_mem_wittGhostSubring hnk hk M hc
  tfae_have 1 → 3 := fun hM p hp _ ↦
    @trace_mem_wittGhostSubring_of_mem_powerSumAddSubmonoid R _ n k p ⟨hp⟩ M hM
  tfae_finish

/-- For any commutative ring `R`, integers `2 ≤ k ≤ n`, and matrix `M : Matrix (Fin n) (Fin n) R`,
`M` is a sum of `k`-th powers if and only if for every prime `p ∣ k`,
`M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R`. -/
theorem mem_powerSumAddSubmonoid_iff_forall_mem_wittGhostSubring {R : Type*} [CommRing R]
    {n k : ℕ} (hnk : k ≤ n) (hk : 2 ≤ k) (M : Matrix (Fin n) (Fin n) R) :
    M ∈ powerSumAddSubmonoid (Fin n) R k ↔
      ∀ p : ℕ, (hp : Nat.Prime p) → p ∣ k →
        have : Fact p.Prime := ⟨hp⟩
        M.trace ∈ Ring.wittGhostSubring p (k.factorization p) R :=
  (tfae_mem_powerSumAddSubmonoid_richman hnk hk M).out 1 3

end Matrix

end SevenPowerDecomp
