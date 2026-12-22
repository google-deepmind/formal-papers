module

public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Stiemke's Theorem of the Alternative

This module establishes Stiemke's theorem of the alternative for homogeneous and constant-row-sum
linear systems over an arbitrary linearly ordered field `K`, proved under standard Lean axioms
from Fourier–Motzkin feasibility duality (`Matrix.exists_mulVec_le_iff_not_exists_dual`):

- `Matrix.exists_pos_mulVec_eq_zero_iff` and `Matrix.xor_exists_pos_mulVec_eq_zero`: either there
  exists a strictly positive vector `y : m → K` satisfying `Aᵀ *ᵥ y = 0`, or there exists a vector
  `z : n → K` such that `A *ᵥ z ≥ 0` and `A *ᵥ z ≠ 0`, and never both.
- `Matrix.exists_pos_mulVec_eq_const_iff`: there exist a strictly positive vector `y : m → K` and
  a scalar `μ : K` with `Aᵀ *ᵥ y = fun _ ↦ μ` if and only if no zero-sum vector `z : n → K`
  satisfies `A *ᵥ z ≥ 0` and `A *ᵥ z ≠ 0`.
- `Matrix.exists_nontrivial_stiemke_separation`: nontrivial separation witnesses on `Fin 2 → ℝ`
  realizing both alternatives.

## Main declarations

- `Matrix.exists_pos_mulVec_eq_zero_iff`: equivalence form of Stiemke's theorem of the alternative
  over any linearly ordered field.
- `Matrix.xor_exists_pos_mulVec_eq_zero`: exclusive-or form of Stiemke's theorem of the
  alternative.
- `Matrix.exists_pos_mulVec_eq_const_iff`: constant-right-hand-side variant of Stiemke's theorem
  for zero-sum primal vectors.
- `Matrix.exists_nontrivial_stiemke_separation`: nontrivial separation witnesses on `Fin 2 → ℝ`
  exhibiting matrices realizing each branch of Stiemke's alternative.

## References

* Yinuo Liu, *There Is No Free Lunch in RLVR: Every pass@1 Gain Has a pass@k Price*,
  arXiv:2610.39295 (2026) (source licensed under CC BY 4.0).
-/

namespace Matrix

public section

section Stiemke

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Stiemke's theorem of the alternative (equivalence form).** Over any linearly ordered field
`K`, a matrix `A : Matrix m n K` admits a strictly positive vector `y : m → K` with `Aᵀ *ᵥ y = 0`
if and only if there is no vector `z : n → K` satisfying `0 ≤ A *ᵥ z` and `A *ᵥ z ≠ 0`. -/
theorem exists_pos_mulVec_eq_zero_iff (A : Matrix m n K) :
    (∃ y : m → K, (∀ i, 0 < y i) ∧ Aᵀ *ᵥ y = 0) ↔ ¬ ∃ z : n → K, 0 ≤ A *ᵥ z ∧ A *ᵥ z ≠ 0 := by
  constructor
  · rintro ⟨y, hy_pos, hAy⟩ ⟨z, hAz_nonneg, hAz_ne⟩
    have hdot_zero : y ⬝ᵥ (A *ᵥ z) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hAy, zero_dotProduct]
    have hne_coord : ∃ i₀ : m, (A *ᵥ z) i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hAz_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne_coord
    have hi₀_pos : 0 < (A *ᵥ z) i₀ := lt_of_le_of_ne (hAz_nonneg i₀) (Ne.symm hi₀)
    have hdot_pos : 0 < y ⬝ᵥ (A *ᵥ z) := by
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy_pos i).le (hAz_nonneg i)) ?_
      exact ⟨i₀, Finset.mem_univ i₀, mul_pos (hy_pos i₀) hi₀_pos⟩
    exact lt_irrefl (0 : K) (hdot_zero ▸ hdot_pos)
  · intro hno
    let D : Matrix (m ⊕ Unit) n K :=
      Matrix.of fun r j ↦ Sum.elim (fun i ↦ -A i j) (fun _ ↦ -∑ i : m, A i j) r
    let d : m ⊕ Unit → K := Sum.elim (fun _ ↦ 0) (fun _ ↦ -1)
    have hD_infeas : ¬ ∃ z' : n → K, D *ᵥ z' ≤ d := by
      rintro ⟨z', hz'⟩
      have hAz'_nonneg : 0 ≤ A *ᵥ z' := by
        intro i
        have hi := hz' (Sum.inl i)
        simp only [D, d, mulVec, dotProduct, of_apply, Sum.elim_inl, neg_mul,
          Finset.sum_neg_distrib, neg_nonpos] at hi
        exact hi
      have hsum_ge_one : (1 : K) ≤ ∑ i : m, (A *ᵥ z') i := by
        have hu := hz' (Sum.inr ())
        simp only [D, d, mulVec, dotProduct, of_apply, Sum.elim_inr, neg_mul,
          Finset.sum_neg_distrib, neg_le_neg_iff] at hu
        have hswap : (∑ j : n, (∑ i : m, A i j) * z' j) = ∑ i : m, (A *ᵥ z') i := by
          simp only [mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_comm
        rwa [hswap] at hu
      have hAz'_ne : A *ᵥ z' ≠ 0 := by
        intro hzero
        simp only [hzero, Pi.zero_apply, Finset.sum_const_zero] at hsum_ge_one
        exact not_lt_of_ge hsum_ge_one zero_lt_one
      exact hno ⟨z', hAz'_nonneg, hAz'_ne⟩
    have hdual : ∃ w : m ⊕ Unit → K, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0 := by
      by_contra hnot_dual
      exact hD_infeas ((D.exists_mulVec_le_iff_not_exists_dual d).mpr hnot_dual)
    obtain ⟨w, hw, hDw, hwd⟩ := hdual
    let u : m → K := fun i ↦ w (Sum.inl i)
    let t : K := w (Sum.inr ())
    have ht_pos : 0 < t := by
      have hwd_eq : w ⬝ᵥ d = -t := by
        simp [d, t, dotProduct, Fintype.sum_sum_type]
      rw [hwd_eq, neg_lt_zero] at hwd
      exact hwd
    refine ⟨fun i ↦ u i + t, fun i ↦ add_pos_of_nonneg_of_pos (hw (Sum.inl i)) ht_pos, ?_⟩
    ext j
    have hj := congrFun hDw j
    simp only [D, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hj ⊢
    have hlin : (∑ i : m, A i j * (u i + t)) =
        (∑ i : m, A i j * u i) + (∑ i : m, A i j) * t := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hlin]
    have hj' : -((∑ i : m, A i j * u i) + (∑ i : m, A i j) * t) = 0 := by
      simpa [u, t, neg_mul, Finset.sum_neg_distrib, neg_add_rev, add_comm] using hj
    exact neg_eq_zero.mp hj'

/-- **Stiemke's theorem of the alternative (exclusive-or form).** Over any linearly ordered field
`K`, either `Aᵀ *ᵥ y = 0` has a strictly positive solution `y : m → K`, or `A *ᵥ z ≥ 0` has a
solution `z : n → K` with `A *ᵥ z ≠ 0`, and never both. -/
theorem xor_exists_pos_mulVec_eq_zero (A : Matrix m n K) :
    Xor (∃ y : m → K, (∀ i, 0 < y i) ∧ Aᵀ *ᵥ y = 0)
      (∃ z : n → K, 0 ≤ A *ᵥ z ∧ A *ᵥ z ≠ 0) :=
  xor_iff_iff_not.mpr A.exists_pos_mulVec_eq_zero_iff

/-- **Constant-row-sum Stiemke theorem of the alternative.** Over any linearly ordered field `K`,
there exist a strictly positive vector `y : m → K` and a scalar `μ : K` such that
`Aᵀ *ᵥ y = fun _ ↦ μ` if and only if no zero-sum vector `z : n → K` satisfies `0 ≤ A *ᵥ z` and
`A *ᵥ z ≠ 0`. -/
theorem exists_pos_mulVec_eq_const_iff (A : Matrix m n K) :
    (∃ (y : m → K) (μ : K), (∀ i, 0 < y i) ∧ Aᵀ *ᵥ y = fun _ ↦ μ) ↔
      ¬ ∃ z : n → K, (∑ j, z j) = 0 ∧ 0 ≤ A *ᵥ z ∧ A *ᵥ z ≠ 0 := by
  by_cases hn : Nonempty n
  · obtain ⟨j₀⟩ := hn
    let A' : Matrix m n K := Matrix.of fun i j ↦ A i j - A i j₀
    have hA'_mul (z : n → K) (i : m) :
        (A' *ᵥ z) i = (A *ᵥ z) i - A i j₀ * ∑ j : n, z j := by
      simp only [A', mulVec, dotProduct, of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hA'T_mul (y : m → K) (j : n) :
        (A'ᵀ *ᵥ y) j = (Aᵀ *ᵥ y) j - (Aᵀ *ᵥ y) j₀ := by
      simp only [A', mulVec, dotProduct, transpose_apply, of_apply, sub_mul,
        Finset.sum_sub_distrib]
    have hlhs :
        (∃ (y : m → K) (μ : K), (∀ i, 0 < y i) ∧ Aᵀ *ᵥ y = fun _ ↦ μ) ↔
          ∃ y : m → K, (∀ i, 0 < y i) ∧ A'ᵀ *ᵥ y = 0 := by
      constructor
      · rintro ⟨y, μ, hy, hAy⟩
        refine ⟨y, hy, funext fun j ↦ ?_⟩
        rw [hA'T_mul, congrFun hAy j, congrFun hAy j₀, sub_self, Pi.zero_apply]
      · rintro ⟨y, hy, hA'y⟩
        refine ⟨y, (Aᵀ *ᵥ y) j₀, hy, funext fun j ↦ ?_⟩
        have hj := congrFun hA'y j
        rw [hA'T_mul, Pi.zero_apply, sub_eq_zero] at hj
        exact hj
    have hrhs :
        (∃ z : n → K, (∑ j, z j) = 0 ∧ 0 ≤ A *ᵥ z ∧ A *ᵥ z ≠ 0) ↔
          ∃ z' : n → K, 0 ≤ A' *ᵥ z' ∧ A' *ᵥ z' ≠ 0 := by
      constructor
      · rintro ⟨z, hz_sum, hAz_nonneg, hAz_ne⟩
        have hAz_eq : A' *ᵥ z = A *ᵥ z := by
          ext i
          rw [hA'_mul, hz_sum, mul_zero, sub_zero]
        exact ⟨z, hAz_eq ▸ hAz_nonneg, hAz_eq ▸ hAz_ne⟩
      · rintro ⟨z', hA'z'_nonneg, hA'z'_ne⟩
        classical
        let s : K := ∑ j : n, z' j
        let z : n → K := z' - Pi.single j₀ s
        have hz_sum : (∑ j : n, z j) = 0 := by
          simp [z, s, Finset.sum_sub_distrib]
        have hAz_eq : A *ᵥ z = A' *ᵥ z' := by
          ext i
          have hAi : (A *ᵥ z) i = (A *ᵥ z') i - A i j₀ * s := by
            simp only [z, mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hj
              simp [Pi.single_eq_of_ne hj]
            · intro hj0
              exact False.elim (hj0 (Finset.mem_univ j₀))
          rw [hAi, hA'_mul]
        exact ⟨z, hz_sum, hAz_eq ▸ hA'z'_nonneg, hAz_eq ▸ hA'z'_ne⟩
    rw [hlhs, A'.exists_pos_mulVec_eq_zero_iff, hrhs]
  · rw [not_nonempty_iff] at hn
    constructor
    · intro _
      rintro ⟨z, _, _, hAz_ne⟩
      apply hAz_ne
      ext i
      simp [mulVec, dotProduct]
    · intro _
      refine ⟨fun _ ↦ 1, 0, fun _ ↦ zero_lt_one, funext fun j ↦ ?_⟩
      exact hn.elim j

/-- Nontrivial separation witnesses on `Fin 2 → ℝ` realizing both branches of Stiemke's
theorem of the alternative. -/
theorem exists_nontrivial_stiemke_separation :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ A₁ᵀ *ᵥ y = 0) ∧
        (¬ ∃ z : Fin 2 → ℝ, 0 ≤ A₁ *ᵥ z ∧ A₁ *ᵥ z ≠ 0) ∧
        (∃ z : Fin 2 → ℝ, 0 ≤ A₂ *ᵥ z ∧ A₂ *ᵥ z ≠ 0) ∧
        (¬ ∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ A₂ᵀ *ᵥ y = 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA₁_pos : ∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ A₁ᵀ *ᵥ y = 0 :=
    ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp [A₁]⟩
  have hA₁_neg : ¬ ∃ z : Fin 2 → ℝ, 0 ≤ A₁ *ᵥ z ∧ A₁ *ᵥ z ≠ 0 :=
    A₁.exists_pos_mulVec_eq_zero_iff.mp hA₁_pos
  have hA₂_pos : ∃ z : Fin 2 → ℝ, 0 ≤ A₂ *ᵥ z ∧ A₂ *ᵥ z ≠ 0 := by
    refine ⟨fun _ ↦ 1, fun i ↦ by simp [A₂], fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp [A₂] at h0
  have hA₂_neg : ¬ ∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ A₂ᵀ *ᵥ y = 0 :=
    fun h ↦ A₂.exists_pos_mulVec_eq_zero_iff.mp h hA₂_pos
  exact ⟨A₁, A₂, inferInstance, hA₁_pos, hA₁_neg, hA₂_pos, hA₂_neg⟩

end Stiemke

end

end Matrix
