module

public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Positive Rank-One Cone Decomposition for Uniformly Elliptic Matrices

This module proves the Evans–Krylov / Motzkin–Wasow matrix cone lemma: for any dimension `n > 0`
and ellipticity constants `0 < λ₁ ≤ Λ₁`, there exists a finite family of unit vectors
`γ : Fin N → EuclideanSpace ℝ (Fin n)` and positive bounds `0 < δ₁ ≤ δ₂` such that:

1. Every symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` satisfying
   `λ₁ ‖ξ‖² ≤ ∑ i j, A i j ξ_i ξ_j ≤ Λ₁ ‖ξ‖²` decomposes as
   `A = ∑ k, c k • (γ k ⊗ γ k)` with `δ₁ ≤ c k ≤ δ₂` for every `k`.
2. Every entry `H i j` of any symmetric matrix `H` is a fixed linear combination of the
   directional quadratic forms `∑ p q, H p q γ_k(p) γ_k(q)`.

## Main declarations

* `TauCeti.PDE.quadForm`, `TauCeti.PDE.rankOne`: quadratic form and rank-one symmetric matrix
  associated to a vector, with evaluation, zero, symmetry, and rank-one quadratic form lemmas.
* `TauCeti.PDE.exists_rankOne_cone_decomposition`: finite positive rank-one decomposition and
  symmetric entry reconstruction for uniformly elliptic matrices.
* `TauCeti.PDE.quadForm_fin2_witness`: concrete nontrivial (`n = 2`) positive and vanishing
  witnesses for `quadForm` and `rankOne`.
-/

public section
noncomputable section
namespace TauCeti.PDE

open Filter Matrix Set Topology

variable {n : ℕ}

/-- Quadratic form `∑ i j, A i j * ξ i * ξ j` of a real `n × n` matrix `A`. -/
def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j

/-- Symmetric rank-one matrix `(v ⊗ v)_{i j} = v i * v j`. -/
def rankOne (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v i * v j

/-- Explicit double-sum expansion of the quadratic form `quadForm A ξ`. -/
theorem quadForm_eq (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm A ξ = ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j := by rfl

/-- Entry formula for the rank-one matrix `rankOne v` at indices `(i, j)`. -/
@[simp]
theorem rankOne_apply (v : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    rankOne v i j = v i * v j := by rfl

/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp]
theorem quadForm_zero (ξ : EuclideanSpace ℝ (Fin n)) : quadForm 0 ξ = 0 := by
  simp [quadForm_eq]

/-- Evaluating any quadratic form at the zero vector yields zero. -/
@[simp]
theorem quadForm_zero_right (A : Matrix (Fin n) (Fin n) ℝ) : quadForm A 0 = 0 := by
  simp [quadForm_eq]

/-- The rank-one matrix associated to the zero vector is the zero matrix. -/
@[simp]
theorem rankOne_zero : rankOne (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j
  simp

/-- The rank-one matrix `rankOne v` is symmetric for every vector `v`. -/
theorem rankOne_isSymm (v : EuclideanSpace ℝ (Fin n)) : (rankOne v).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

private theorem matrix_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n) :
    (∑ k ∈ s, f k) a b = ∑ k ∈ s, f k a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Matrix.add_apply, ih]

private theorem quadForm_add (A B : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (A + B) ξ = quadForm A ξ + quadForm B ξ := by
  simp only [quadForm_eq]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply]
  ring

private theorem quadForm_sub (A B : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (A - B) ξ = quadForm A ξ - quadForm B ξ := by
  simp only [quadForm_eq]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply]
  ring

private theorem quadForm_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • A) ξ = c * quadForm A ξ := by
  simp only [quadForm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  ring

private theorem quadForm_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (∑ k ∈ s, f k) ξ = ∑ k ∈ s, quadForm (f k) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, quadForm_add, ih, Finset.sum_insert ha]

/-- The quadratic form of the rank-one matrix `rankOne v` evaluated at `ξ` equals
`(∑ i, v i * ξ i) ^ 2`. -/
theorem quadForm_rankOne (v ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (rankOne v) ξ = (∑ i : Fin n, v i * ξ i) ^ 2 := by
  simp only [quadForm_eq, rankOne_apply, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem quadForm_rankOne_nonneg (v ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadForm (rankOne v) ξ := by
  rw [quadForm_rankOne]
  exact sq_nonneg _

private theorem quadForm_rankOne_le_norm_sq {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    quadForm (rankOne v) ξ ≤ ‖ξ‖ ^ 2 := by
  rw [quadForm_rankOne]
  have hcs : (∑ i : Fin n, v i * ξ i) ^ 2 ≤
      (∑ i : Fin n, v i ^ 2) * (∑ i : Fin n, ξ i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ v i) (fun i ↦ ξ i)
  have hnv : ∑ i : Fin n, v i ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnξ : ∑ i : Fin n, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnv, hnξ, hv, one_pow, one_mul] at hcs
  exact hcs

private theorem continuous_entry (i j : Fin n) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A i j) :=
  continuous_pi_iff.mp (continuous_pi_iff.mp continuous_id i) j

private theorem continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous fun x ↦ ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous fun x ↦ ∑ k ∈ s, f k x :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfun : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact h1.add h2

private theorem continuous_quadForm (ξ : EuclideanSpace ℝ (Fin n)) :
    Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ quadForm A ξ := by
  have h : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ quadForm A ξ) =
      fun A ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * ξ i * ξ j := by
    ext A; exact quadForm_eq A ξ
  rw [h]
  refine continuous_sum_aux _ _ fun i _ ↦ continuous_sum_aux _ _ fun j _ ↦ ?_
  exact ((continuous_entry i j).mul continuous_const).mul continuous_const

/-- Standard unit basis vector `e_i` in `EuclideanSpace ℝ (Fin n)`. -/
private def stdBasisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private theorem stdBasisVec_apply (i k : Fin n) :
    stdBasisVec i k = if k = i then (1 : ℝ) else 0 := by
  simp [stdBasisVec]

private theorem norm_stdBasisVec (i : Fin n) : ‖stdBasisVec i‖ = 1 := by
  have hsq : ‖stdBasisVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin n, ‖stdBasisVec i k‖ ^ 2 = if k = i then (1 : ℝ) else 0 := by
      intro k
      rw [stdBasisVec_apply]
      split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hnn : 0 ≤ ‖stdBasisVec i‖ := norm_nonneg _
  nlinarith

/-- Standard spanning unit vectors `e_i` (when `i = j`) and `(e_i + e_j) / √2` (when `i ≠ j`). -/
private def baseDir (p : Fin n × Fin n) : EuclideanSpace ℝ (Fin n) :=
  if p.1 = p.2 then stdBasisVec p.1
  else (Real.sqrt 2)⁻¹ • (stdBasisVec p.1 + stdBasisVec p.2)

private theorem norm_baseDir (p : Fin n × Fin n) : ‖baseDir p‖ = 1 := by
  unfold baseDir
  split_ifs with h
  · exact norm_stdBasisVec p.1
  · have hsum_sq : ‖stdBasisVec p.1 + stdBasisVec p.2‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin n,
          ‖(stdBasisVec p.1 + stdBasisVec p.2) k‖ ^ 2 =
            (if k = p.1 then (1 : ℝ) else 0) + (if k = p.2 then (1 : ℝ) else 0) := by
        intro k
        simp only [PiLp.add_apply, stdBasisVec_apply]
        by_cases hk1 : k = p.1
        · subst hk1; simp [h]
        · by_cases hk2 : k = p.2
          · subst hk2; simp [Ne.symm h]
          · simp [hk1, hk2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    have hnorm_sum : ‖stdBasisVec p.1 + stdBasisVec p.2‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)),
      hnorm_sum, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by norm_num))]

private theorem quadForm_baseDir_eq (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm)
    (i j : Fin n) :
    quadForm H (baseDir (i, j)) =
      if i = j then H i i else (1 / 2 : ℝ) * (H i i + 2 * H i j + H j j) := by
  unfold baseDir
  dsimp only
  split_ifs with hij
  · subst hij
    rw [quadForm_eq]
    simp_rw [stdBasisVec_apply]
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, H a b * (if a = i then (1 : ℝ) else 0) * (if b = i then (1 : ℝ) else 0) =
          if a = i then H a i else 0 := by
      intro a
      by_cases hai : a = i
      · subst hai
        simp only [ite_true, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      · simp [hai]
    simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    rw [quadForm_eq]
    have h1 : ∀ a b : Fin n,
        H a b * ((Real.sqrt 2)⁻¹ • (stdBasisVec i + stdBasisVec j)) a *
          ((Real.sqrt 2)⁻¹ • (stdBasisVec i + stdBasisVec j)) b =
          (1 / 2 : ℝ) * (H a b *
            ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
            ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0))) := by
      intro a b
      simp only [PiLp.smul_apply, PiLp.add_apply, stdBasisVec_apply, smul_eq_mul]
      calc
        H a b * ((Real.sqrt 2)⁻¹ * ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0))) *
            ((Real.sqrt 2)⁻¹ * ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0)))
          = ((Real.sqrt 2)⁻¹) ^ 2 * (H a b *
              ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
              ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0))) := by ring
        _ = (1 / 2 : ℝ) * (H a b *
              ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
              ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0))) := by rw [hsq]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, H a b *
          ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
          ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0)) =
          ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) * (H a i + H a j) := by
      intro a
      set c_a : ℝ := (if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)
      have hb : ∀ b : Fin n,
          H a b * c_a * ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0)) =
            c_a * ((if b = i then H a b else 0) + (if b = j then H a b else 0)) := by
        intro b
        by_cases hbi : b = i
        · subst hbi; simp [hij]; ring
        · by_cases hbj : b = j
          · subst hbj; simp [Ne.symm hij]; ring
          · simp [hbi, hbj]
      simp_rw [hb, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    simp_rw [hinner]
    have houter : ∀ a : Fin n,
        ((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) * (H a i + H a j) =
          (if a = i then H a i + H a j else 0) + (if a = j then H a i + H a j else 0) := by
      intro a
      by_cases hai : a = i
      · subst hai; simp [hij]
      · by_cases haj : a = j
        · subst haj; simp [Ne.symm hij]
        · simp [hai, haj]
    simp_rw [houter, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hji : H j i = H i j := by
      have := congr_fun (congr_fun hH i) j
      simpa [transpose_apply] using this
    rw [hji]
    ring

/-- Explicit linear expansion coefficients of a symmetric matrix `E` in the spanning set
`{rankOne (baseDir p) | p : Fin n × Fin n}`. -/
private def baseCoeff (E : Matrix (Fin n) (Fin n) ℝ) (p : Fin n × Fin n) : ℝ :=
  if p.1 = p.2 then E p.1 p.1 - ∑ k ∈ Finset.univ.erase p.1, E p.1 k else E p.1 p.2

private theorem rankOne_baseDir_apply (p : Fin n × Fin n) (a b : Fin n) :
    rankOne (baseDir p) a b =
      if p.1 = p.2 then
        (if a = p.1 ∧ b = p.1 then 1 else 0)
      else
        (1 / 2 : ℝ) *
          (((if a = p.1 then (1 : ℝ) else 0) + (if a = p.2 then 1 else 0)) *
            ((if b = p.1 then (1 : ℝ) else 0) + (if b = p.2 then 1 else 0))) := by
  rw [rankOne_apply]
  unfold baseDir
  by_cases hp : p.1 = p.2
  · simp only [hp, ite_true, stdBasisVec_apply]
    by_cases ha : a = p.2 <;> by_cases hb : b = p.2 <;> simp [ha, hb]
  · simp only [hp, ite_false, PiLp.smul_apply, PiLp.add_apply, stdBasisVec_apply, smul_eq_mul]
    have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    calc
      (Real.sqrt 2)⁻¹ * ((if a = p.1 then (1 : ℝ) else 0) + (if a = p.2 then 1 else 0)) *
          ((Real.sqrt 2)⁻¹ * ((if b = p.1 then (1 : ℝ) else 0) + (if b = p.2 then 1 else 0)))
        = ((Real.sqrt 2)⁻¹) ^ 2 *
            (((if a = p.1 then (1 : ℝ) else 0) + (if a = p.2 then 1 else 0)) *
              ((if b = p.1 then (1 : ℝ) else 0) + (if b = p.2 then 1 else 0))) := by ring
      _ = (1 / 2 : ℝ) *
            (((if a = p.1 then (1 : ℝ) else 0) + (if a = p.2 then 1 else 0)) *
              ((if b = p.1 then (1 : ℝ) else 0) + (if b = p.2 then 1 else 0))) := by rw [hsq]

private theorem sum_baseCoeff_smul_rankOne (E : Matrix (Fin n) (Fin n) ℝ) (hE : E.IsSymm) :
    ∑ p : Fin n × Fin n, baseCoeff E p • rankOne (baseDir p) = E := by
  ext a b
  rw [matrix_sum_apply, Fintype.sum_prod_type]
  have hsymm : ∀ x y : Fin n, E y x = E x y := fun x y ↦ by
    have := congr_fun (congr_fun hE x) y
    simpa [transpose_apply] using this
  by_cases hab : a = b
  · subst hab
    have hterm : ∀ i j : Fin n,
        (baseCoeff E (i, j) • rankOne (baseDir (i, j))) a a =
          (if i = a ∧ j = a then E a a - ∑ k ∈ Finset.univ.erase a, E a k else 0) +
          (if i = a ∧ j ≠ a then (1 / 2 : ℝ) * E a j else 0) +
          (if i ≠ a ∧ j = a then (1 / 2 : ℝ) * E i a else 0) := by
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul, rankOne_baseDir_apply]
      unfold baseCoeff
      dsimp only
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia, Ne.symm hia]
      · by_cases hia : i = a
        · subst hia
          have hja : j ≠ i := Ne.symm hij
          simp [hij, hja, mul_comm]
        · by_cases hja : j = a
          · subst hja
            have hji : j ≠ i := Ne.symm hij
            simp [hij, hji, mul_comm]
          · simp [hij, hia, hja, Ne.symm hia, Ne.symm hja]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = a ∧ j = a then E a a - ∑ k ∈ Finset.univ.erase a, E a k else 0) =
          E a a - ∑ k ∈ Finset.univ.erase a, E a k := by
      have hi : ∀ i : Fin n,
          ∑ j : Fin n, (if i = a ∧ j = a then E a a - ∑ k ∈ Finset.univ.erase a, E a k else 0) =
            if i = a then E a a - ∑ k ∈ Finset.univ.erase a, E a k else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = a ∧ j ≠ a then (1 / 2 : ℝ) * E a j else 0) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase a, E a k := by
      have hi : ∀ i : Fin n,
          ∑ j : Fin n, (if i = a ∧ j ≠ a then (1 / 2 : ℝ) * E a j else 0) =
            if i = a then ∑ j ∈ Finset.univ.erase a, (1 / 2 : ℝ) * E a j else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia
          simp only [true_and, ite_true]
          rw [← Finset.sum_filter]
          congr 1
          ext j
          simp [Finset.mem_erase]
        · simp [hia]
      simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
    have h3 : ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ a ∧ j = a then (1 / 2 : ℝ) * E i a else 0) =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.univ.erase a, E a k := by
      have hi : ∀ i : Fin n,
          ∑ j : Fin n, (if i ≠ a ∧ j = a then (1 / 2 : ℝ) * E i a else 0) =
            if i ≠ a then (1 / 2 : ℝ) * E a i else 0 := by
        intro i
        by_cases hia : i ≠ a
        · simp [hia, hsymm a i]
        · simp [hia]
      simp_rw [hi, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ≠ a) = Finset.univ.erase a := by
        ext i; simp [Finset.mem_erase]
      rw [hfilt, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  · have hba : b ≠ a := Ne.symm hab
    have hterm : ∀ i j : Fin n,
        (baseCoeff E (i, j) • rankOne (baseDir (i, j))) a b =
          (if i = a ∧ j = b then (1 / 2 : ℝ) * E a b else 0) +
          (if i = b ∧ j = a then (1 / 2 : ℝ) * E b a else 0) := by
      intro i j
      rw [Matrix.smul_apply, smul_eq_mul, rankOne_baseDir_apply]
      unfold baseCoeff
      dsimp only
      by_cases hij : i = j
      · subst hij
        have hna : ¬(a = i ∧ b = i) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
        have h1 : ¬(i = a ∧ i = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
        have h2 : ¬(i = b ∧ i = a) := fun ⟨h1, h2⟩ ↦ hab (h2.symm.trans h1)
        simp [hna, h1, h2]
      · by_cases h1 : i = a ∧ j = b
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hab, hba, mul_comm]
        · by_cases h2 : i = b ∧ j = a
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hab, hba, mul_comm]
          · have hzero :
                (((if a = i then (1 : ℝ) else 0) + (if a = j then 1 else 0)) *
                  ((if b = i then (1 : ℝ) else 0) + (if b = j then 1 else 0))) = 0 := by
              by_cases hai : a = i
              · subst hai
                have hbj : b ≠ j := fun h ↦ h1 ⟨rfl, h.symm⟩
                simp [hba, hbj]
              · by_cases haj : a = j
                · subst haj
                  have hbi : b ≠ i := fun h ↦ h2 ⟨h.symm, rfl⟩
                  simp [hbi, hba]
                · simp [hai, haj]
            simp [hij, h1, h2, hzero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = a ∧ j = b then (1 / 2 : ℝ) * E a b else 0) = (1 / 2 : ℝ) * E a b := by
      have hi : ∀ i : Fin n,
          ∑ j : Fin n, (if i = a ∧ j = b then (1 / 2 : ℝ) * E a b else 0) =
            if i = a then (1 / 2 : ℝ) * E a b else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia; simp
        · simp [hia]
      simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hs2 : ∑ i : Fin n, ∑ j : Fin n,
        (if i = b ∧ j = a then (1 / 2 : ℝ) * E b a else 0) = (1 / 2 : ℝ) * E a b := by
      have hi : ∀ i : Fin n,
          ∑ j : Fin n, (if i = b ∧ j = a then (1 / 2 : ℝ) * E b a else 0) =
            if i = b then (1 / 2 : ℝ) * E b a else 0 := by
        intro i
        by_cases hib : i = b
        · subst hib; simp
        · simp [hib]
      simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsymm a b]
    rw [hs1, hs2]
    ring

private theorem abs_baseCoeff_le {E : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hE : ∀ i j : Fin n, |E i j| ≤ ε) (p : Fin n × Fin n) :
    |baseCoeff E p| ≤ (n : ℝ) * ε := by
  unfold baseCoeff
  split_ifs with h
  · calc
      |E p.1 p.1 - ∑ k ∈ Finset.univ.erase p.1, E p.1 k|
        ≤ |E p.1 p.1| + |∑ k ∈ Finset.univ.erase p.1, E p.1 k| := abs_sub _ _
      _ ≤ |E p.1 p.1| + ∑ k ∈ Finset.univ.erase p.1, |E p.1 k| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ε + ∑ _k ∈ Finset.univ.erase p.1, ε := by
          gcongr
          · exact hE p.1 p.1
          · exact hE p.1 _
      _ = (1 + ((Finset.univ.erase p.1).card : ℝ)) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ = (n : ℝ) * ε := by
          have hcard : (Finset.univ.erase p.1).card + 1 = n := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_fin]
            have hpos : 0 < n := Fin.pos p.1
            omega
          have hcardR : (1 : ℝ) + ((Finset.univ.erase p.1).card : ℝ) = (n : ℝ) := by
            exact_mod_cast (add_comm 1 _).trans hcard
          rw [hcardR]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fin.pos p.1)
    calc
      |E p.1 p.2| ≤ ε := hE p.1 p.2
      _ = 1 * ε := (one_mul ε).symm
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hn1 hε

/-- Spectral rank-one decomposition of a real symmetric matrix with quadratic form bounds. -/
private theorem spectral_rankOne_decomp {B : Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hB : B.IsSymm)
    (hquad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      c₁ * ‖ξ‖ ^ 2 ≤ quadForm B ξ ∧ quadForm B ξ ≤ c₂ * ‖ξ‖ ^ 2) :
    ∃ (v : Fin n → EuclideanSpace ℝ (Fin n)) (μ : Fin n → ℝ),
      (∀ r, ‖v r‖ = 1) ∧
      (∀ r, c₁ ≤ μ r ∧ μ r ≤ c₂) ∧
      B = ∑ r : Fin n, μ r • rankOne (v r) := by
  have hH : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB
  refine ⟨fun r ↦ hH.eigenvectorBasis r, hH.eigenvalues, ?_, ?_, ?_⟩
  · intro r
    exact hH.eigenvectorBasis.orthonormal.1 r
  · intro r
    have hv : ‖hH.eigenvectorBasis r‖ = 1 := hH.eigenvectorBasis.orthonormal.1 r
    have heig : hH.eigenvalues r = quadForm B (hH.eigenvectorBasis r) := by
      rw [hH.eigenvalues_eq r, RCLike.re_to_real]
      simp only [dotProduct, star_trivial, mulVec, quadForm_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heig]
    have hq := hquad (hH.eigenvectorBasis r)
    simpa [hv] using hq
  · have hspec := hH.spectral_theorem
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hH.eigenvalues
    have hB_eq : B = U * D * Uᵀ := by
      rw [hspec, Unitary.conjStarAlgAut_apply]
      have hD : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = D := rfl
      have hUstar : star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = Uᵀ := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [hD, hUstar]
    ext i j
    have hBij : B i j = (U * D * Uᵀ) i j := congr_fun (congr_fun hB_eq i) j
    rw [hBij, matrix_sum_apply, Matrix.mul_apply]
    have hterm : ∀ r : Fin n,
        (U * D) i r * Uᵀ r j =
          (hH.eigenvalues r • rankOne (hH.eigenvectorBasis r)) i j := by
      intro r
      rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, rankOne_apply]
      have hUD : ∑ k : Fin n, U i k * D k r = U i r * hH.eigenvalues r := by
        have hk : ∀ k : Fin n, U i k * D k r = if k = r then U i r * hH.eigenvalues r else 0 := by
          intro k
          dsimp only [D]
          rw [Matrix.diagonal_apply]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp [hkr]
        simp_rw [hk, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hUD]
      have hU1 : U i r = (hH.eigenvectorBasis r) i :=
        Matrix.IsHermitian.eigenvectorUnitary_apply hH i r
      have hU2 : U j r = (hH.eigenvectorBasis r) j :=
        Matrix.IsHermitian.eigenvectorUnitary_apply hH j r
      rw [hU1, hU2]
      ring
    exact Finset.sum_congr rfl fun r _ ↦ hterm r

/-- Compactness of the set of symmetric matrices with quadratic form in `[c₁, c₂]`. -/
private theorem isCompact_ellipticSet {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : c₁ ≤ c₂) :
    IsCompact {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm ∧
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        c₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ c₂ * ‖ξ‖ ^ 2} := by
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | A.IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      c₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ c₂ * ‖ξ‖ ^ 2}
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Icc (-(3 * c₂)) (3 * c₂)
  have hbox_cpt : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K ⊆ box := by
    intro A hA i _ j _
    rcases hA with ⟨hAsymm, hAq⟩
    have hdiag : ∀ k : Fin n, 0 ≤ A k k ∧ A k k ≤ c₂ := by
      intro k
      have hk := hAq (stdBasisVec k)
      have hnorm : ‖stdBasisVec k‖ = 1 := norm_stdBasisVec k
      have hqk : quadForm A (stdBasisVec k) = A k k := by
        simpa [baseDir] using quadForm_baseDir_eq A hAsymm k k
      rw [hnorm, one_pow, mul_one, mul_one, hqk] at hk
      exact ⟨le_trans hc₁ hk.1, hk.2⟩
    by_cases hij : i = j
    · subst hij
      have h := hdiag i
      exact ⟨by linarith, by linarith⟩
    · have hbd := hAq (baseDir (i, j))
      rw [norm_baseDir, one_pow, mul_one, mul_one, quadForm_baseDir_eq A hAsymm i j,
        ite_eq_right_iff.2 fun h ↦ absurd h hij] at hbd
      have hi := hdiag i
      have hj := hdiag j
      exact ⟨by linarith, by linarith⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} := by
      have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm} =
          ⋂ i : Fin n, ⋂ j : Fin n, {A : Matrix (Fin n) (Fin n) ℝ | A j i = A i j} := by
        ext A
        simp only [mem_ofPred_eq, mem_iInter]
        constructor
        · intro h i j
          have := congr_fun (congr_fun h i) j
          simpa [transpose_apply] using this
        · intro h
          ext i j
          simpa [transpose_apply] using h i j
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (continuous_entry j i) (continuous_entry i j)
    have h2 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
        ∀ ξ : EuclideanSpace ℝ (Fin n),
          c₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ c₂ * ‖ξ‖ ^ 2} := by
      have heq : {A : Matrix (Fin n) (Fin n) ℝ |
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            c₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ c₂ * ‖ξ‖ ^ 2} =
          ⋂ ξ : EuclideanSpace ℝ (Fin n),
            ({A | c₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ} ∩ {A | quadForm A ξ ≤ c₂ * ‖ξ‖ ^ 2}) := by
        ext A
        simp [mem_iInter, mem_inter_iff]
      rw [heq]
      refine isClosed_iInter fun ξ ↦ IsClosed.inter ?_ ?_
      · exact isClosed_le continuous_const (continuous_quadForm ξ)
      · exact isClosed_le (continuous_quadForm ξ) continuous_const
    exact h1.inter h2
  exact hbox_cpt.of_isClosed_subset hK_closed hK_sub

/-- Positive rank-one cone decomposition for uniformly elliptic symmetric matrices together with
fixed linear entry reconstruction from the directional quadratic forms. -/
theorem exists_rankOne_cone_decomposition {lam₁ Lam₁ : ℝ}
    (hn : 0 < n) (hlam : 0 < lam₁) (hLam : lam₁ ≤ Lam₁) :
    ∃ (N : ℕ) (γ : Fin N → EuclideanSpace ℝ (Fin n)) (δ₁ δ₂ : ℝ),
      0 < N ∧ 0 < δ₁ ∧ δ₁ ≤ δ₂ ∧
      (∀ k, ‖γ k‖ = 1) ∧
      (∀ (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
        (∀ ξ : EuclideanSpace ℝ (Fin n),
          lam₁ * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ Lam₁ * ‖ξ‖ ^ 2) →
        ∃ c : Fin N → ℝ, (∀ k, δ₁ ≤ c k ∧ c k ≤ δ₂) ∧
          ∀ i j, A i j = ∑ k, c k * (γ k i * γ k j)) ∧
      (∀ i j : Fin n,
        ∃ α : Fin N → ℝ,
          ∀ (H : Matrix (Fin n) (Fin n) ℝ), H.IsSymm →
            H i j = ∑ k, α k * quadForm H (γ k)) := by
  classical
  let K : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | A.IsSymm ∧ ∀ ξ : EuclideanSpace ℝ (Fin n),
      (lam₁ / 2) * ‖ξ‖ ^ 2 ≤ quadForm A ξ ∧ quadForm A ξ ≤ Lam₁ * ‖ξ‖ ^ 2}
  have hK_cpt : IsCompact K := isCompact_ellipticSet (by linarith) (by linarith)
  let S₀ : Matrix (Fin n) (Fin n) ℝ := ∑ p : Fin n × Fin n, rankOne (baseDir p)
  have hS₀_symm : S₀.IsSymm := by
    ext i j
    rw [transpose_apply]
    dsimp only [S₀]
    rw [matrix_sum_apply, matrix_sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [rankOne_apply, mul_comm]
  have hS₀_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ quadForm S₀ ξ ∧ quadForm S₀ ξ ≤ ((n * n : ℕ) : ℝ) * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [quadForm_sum]
    constructor
    · exact Finset.sum_nonneg fun p _ ↦ quadForm_rankOne_nonneg _ _
    · calc
        ∑ p : Fin n × Fin n, quadForm (rankOne (baseDir p)) ξ
          ≤ ∑ _p : Fin n × Fin n, ‖ξ‖ ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ quadForm_rankOne_le_norm_sq (norm_baseDir p) ξ
        _ = ((n * n : ℕ) : ℝ) * ‖ξ‖ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnn_pos : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hn hn
  let ε₀ : ℝ := lam₁ / (4 * ((n * n : ℕ) : ℝ))
  have hε₀_pos : 0 < ε₀ := div_pos hlam (by positivity)
  let r₀ : ℝ := ε₀ / (2 * (n : ℝ))
  have hr₀_pos : 0 < r₀ := div_pos hε₀_pos (by positivity)
  let U : Matrix (Fin n) (Fin n) ℝ → Set (Matrix (Fin n) (Fin n) ℝ) :=
    fun A₀ ↦ {A | ∀ i j : Fin n, |A i j - A₀ i j| < r₀}
  have hU_open : ∀ A₀, IsOpen (U A₀) := by
    intro A₀
    have heq : U A₀ = ⋂ i : Fin n, ⋂ j : Fin n,
        {A : Matrix (Fin n) (Fin n) ℝ | |A i j - A₀ i j| < r₀} := by
      ext A; simp [U, mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (((continuous_entry i j).sub continuous_const).abs) continuous_const
  have hK_cov : K ⊆ ⋃ A₀ ∈ K, U A₀ := by
    intro A hA
    refine mem_iUnion₂.2 ⟨A, hA, fun i j ↦ ?_⟩
    simpa using hr₀_pos
  obtain ⟨Tset, hTK, hTfin, hTcov⟩ :=
    hK_cpt.elim_finite_subcover_image (fun A₀ _ ↦ hU_open A₀) hK_cov
  let T : Finset (Matrix (Fin n) (Fin n) ℝ) := hTfin.toFinset
  have hT_sub : ∀ A₀ ∈ T, A₀ ∈ K := fun A₀ hA₀ ↦ hTK (hTfin.mem_toFinset.1 hA₀)
  -- Spectral decomposition of `A₀ - ε₀ • S₀` for each `A₀ ∈ T`.
  have hspec_T : ∀ A₀ : T,
      ∃ (v : Fin n → EuclideanSpace ℝ (Fin n)) (μ : Fin n → ℝ),
        (∀ r, ‖v r‖ = 1) ∧
        (∀ r, lam₁ / 4 ≤ μ r ∧ μ r ≤ Lam₁) ∧
        (A₀ : Matrix (Fin n) (Fin n) ℝ) - ε₀ • S₀ = ∑ r : Fin n, μ r • rankOne (v r) := by
    intro A₀
    have hA₀K : (A₀ : Matrix (Fin n) (Fin n) ℝ) ∈ K := hT_sub A₀.val A₀.property
    rcases hA₀K with ⟨hA₀s, hA₀q⟩
    have hBs : ((A₀ : Matrix (Fin n) (Fin n) ℝ) - ε₀ • S₀).IsSymm := by
      ext i j
      have ha := congr_fun (congr_fun hA₀s i) j
      have hs := congr_fun (congr_fun hS₀_symm i) j
      rw [transpose_apply] at ha hs ⊢
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, ha, hs]
    refine spectral_rankOne_decomp hBs fun ξ ↦ ?_
    rw [quadForm_sub, quadForm_smul]
    have hqA := hA₀q ξ
    have hqS := hS₀_quad ξ
    have hmul : ε₀ * (((n * n : ℕ) : ℝ) * ‖ξ‖ ^ 2) = (lam₁ / 4) * ‖ξ‖ ^ 2 := by
      dsimp only [ε₀]
      field_simp [hnn_pos.ne']
    constructor
    · have h1 : ε₀ * quadForm S₀ ξ ≤ ε₀ * (((n * n : ℕ) : ℝ) * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hqS.2 hε₀_pos.le
      linarith
    · have h2 : 0 ≤ ε₀ * quadForm S₀ ξ := mul_nonneg hε₀_pos.le hqS.1
      linarith
  choose vT μT hvT_norm hμT_bd hspecT_eq using hspec_T
  -- Package the finite index set `((Fin n × Fin n) ⊕ (T × Fin n))` into `Fin N`.
  let ι := (Fin n × Fin n) ⊕ (T × Fin n)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let N : ℕ := Fintype.card ι
  let γ_raw : ι → EuclideanSpace ℝ (Fin n) := Sum.elim baseDir (fun q ↦ vT q.1 q.2)
  let γ : Fin N → EuclideanSpace ℝ (Fin n) := γ_raw ∘ e
  have hN_pos : 0 < N := by
    have hne : Nonempty ι := ⟨Sum.inl (⟨0, hn⟩, ⟨0, hn⟩)⟩
    exact Fintype.card_pos_iff.2 hne
  have hγ_norm : ∀ k : Fin N, ‖γ k‖ = 1 := by
    intro k
    dsimp only [γ, Function.comp_apply, γ_raw]
    cases e k with
    | inl p => exact norm_baseDir p
    | inr q => exact hvT_norm q.1 q.2
  -- Define `S_all = ∑ k, rankOne (γ k)` and choose `η₀ = λ₁ / (2 N)`.
  let S_all : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin N, rankOne (γ k)
  have hSall_symm : S_all.IsSymm := by
    ext i j
    rw [transpose_apply]
    dsimp only [S_all]
    rw [matrix_sum_apply, matrix_sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rankOne_apply, mul_comm]
  have hSall_quad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ quadForm S_all ξ ∧ quadForm S_all ξ ≤ (N : ℝ) * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [quadForm_sum]
    constructor
    · exact Finset.sum_nonneg fun k _ ↦ quadForm_rankOne_nonneg _ _
    · calc
        ∑ k : Fin N, quadForm (rankOne (γ k)) ξ
          ≤ ∑ _k : Fin N, ‖ξ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ quadForm_rankOne_le_norm_sq (hγ_norm k) ξ
        _ = (N : ℝ) * ‖ξ‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let η₀ : ℝ := lam₁ / (2 * (N : ℝ))
  have hη₀_pos : 0 < η₀ := div_pos hlam (by positivity)
  let M_c : ℝ := max Lam₁ ((3 / 2 : ℝ) * ε₀)
  have hM_c_nn : 0 ≤ M_c := le_trans (by linarith) (le_max_left _ _)
  let δ₁ : ℝ := η₀
  let δ₂ : ℝ := M_c + η₀
  refine ⟨N, γ, δ₁, δ₂, hN_pos, hη₀_pos, by linarith, hγ_norm, ?_, ?_⟩
  · -- Part 1: Positive rank-one decomposition of every uniformly elliptic `A`.
    intro A hAsymm hAquad
    let A' : Matrix (Fin n) (Fin n) ℝ := A - η₀ • S_all
    have hA'symm : A'.IsSymm := by
      ext i j
      have ha := congr_fun (congr_fun hAsymm i) j
      have hs := congr_fun (congr_fun hSall_symm i) j
      rw [transpose_apply] at ha hs ⊢
      dsimp only [A']
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, ha, hs]
    have hA'K : A' ∈ K := by
      refine ⟨hA'symm, fun ξ ↦ ?_⟩
      rw [quadForm_sub, quadForm_smul]
      have hqA := hAquad ξ
      have hqS := hSall_quad ξ
      have hmul : η₀ * ((N : ℝ) * ‖ξ‖ ^ 2) = (lam₁ / 2) * ‖ξ‖ ^ 2 := by
        dsimp only [η₀]
        field_simp [hN_real_pos.ne']
      constructor
      · have h1 : η₀ * quadForm S_all ξ ≤ η₀ * ((N : ℝ) * ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hqS.2 hη₀_pos.le
        linarith
      · have h2 : 0 ≤ η₀ * quadForm S_all ξ := mul_nonneg hη₀_pos.le hqS.1
        linarith
    obtain ⟨A₀, hA₀Tset, hA'U⟩ := mem_iUnion₂.1 (hTcov hA'K)
    have hA₀T : A₀ ∈ T := hTfin.mem_toFinset.2 hA₀Tset
    let a₀ : T := ⟨A₀, hA₀T⟩
    let E : Matrix (Fin n) (Fin n) ℝ := A' - A₀
    have hA₀symm : A₀.IsSymm := (hT_sub A₀ hA₀T).1
    have hEsymm : E.IsSymm := by
      ext i j
      have ha' := congr_fun (congr_fun hA'symm i) j
      have ha0 := congr_fun (congr_fun hA₀symm i) j
      rw [transpose_apply] at ha' ha0 ⊢
      dsimp only [E]
      rw [Matrix.sub_apply, Matrix.sub_apply, ha', ha0]
    have hE_abs : ∀ i j : Fin n, |E i j| ≤ r₀ := fun i j ↦ (hA'U i j).le
    have hcoeff_bd : ∀ p : Fin n × Fin n, |baseCoeff E p| ≤ ε₀ / 2 := by
      intro p
      have h1 := abs_baseCoeff_le hr₀_pos.le hE_abs p
      have hnr : (n : ℝ) * r₀ = ε₀ / 2 := by
        dsimp only [r₀]
        field_simp [hn_pos.ne']
      rwa [hnr] at h1
    -- Raw nonnegative coefficients for `A'`.
    let c_raw : ι → ℝ :=
      Sum.elim (fun p ↦ ε₀ + baseCoeff E p) (fun q ↦ if q.1 = a₀ then μT a₀ q.2 else 0)
    have hc_raw_bd : ∀ z : ι, 0 ≤ c_raw z ∧ c_raw z ≤ M_c := by
      intro z
      cases z with
      | inl p =>
        dsimp only [c_raw, Sum.elim_inl]
        have hbp := abs_le.1 (hcoeff_bd p)
        exact ⟨by linarith, le_trans (by linarith) (le_max_right _ _)⟩
      | inr q =>
        dsimp only [c_raw, Sum.elim_inr]
        split_ifs
        · have hμ := hμT_bd a₀ q.2
          exact ⟨by linarith, le_trans hμ.2 (le_max_left _ _)⟩
        · exact ⟨le_rfl, hM_c_nn⟩
    have hA'_eq : A' = ∑ z : ι, c_raw z • rankOne (γ_raw z) := by
      rw [Fintype.sum_sum_type]
      have hleft :
          ∑ p : Fin n × Fin n, (ε₀ + baseCoeff E p) • rankOne (baseDir p) =
            ε₀ • S₀ + E := by
        simp_rw [add_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [sum_baseCoeff_smul_rankOne E hEsymm]
      have hright :
          ∑ q : T × Fin n, (if q.1 = a₀ then μT a₀ q.2 else 0) • rankOne (vT q.1 q.2) =
            A₀ - ε₀ • S₀ := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ t : T,
            ∑ r : Fin n, (if t = a₀ then μT a₀ r else 0) • rankOne (vT t r) =
              if t = a₀ then ∑ r : Fin n, μT a₀ r • rankOne (vT a₀ r) else 0 := by
          intro t
          by_cases ht : t = a₀
          · subst ht; simp
          · simp [ht]
        simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact (hspecT_eq a₀).symm
      dsimp only [c_raw, γ_raw, Sum.elim_inl, Sum.elim_inr]
      rw [hleft, hright]
      dsimp only [E]
      abel
    refine ⟨fun k ↦ c_raw (e k) + η₀, ?_, ?_⟩
    · intro k
      have hb := hc_raw_bd (e k)
      exact ⟨by dsimp only [δ₁]; linarith, by dsimp only [δ₂]; linarith⟩
    · intro i j
      have hA_eq : A = ∑ k : Fin N, (c_raw (e k) + η₀) • rankOne (γ k) := by
        have hsum_e : ∑ k : Fin N, c_raw (e k) • rankOne (γ k) = A' := by
          rw [hA'_eq]
          exact Equiv.sum_comp e (fun z ↦ c_raw z • rankOne (γ_raw z))
        calc
          A = A' + η₀ • S_all := by simp [A']
          _ = (∑ k : Fin N, c_raw (e k) • rankOne (γ k)) +
              ∑ k : Fin N, η₀ • rankOne (γ k) := by
              rw [hsum_e, Finset.smul_sum]
          _ = ∑ k : Fin N, (c_raw (e k) + η₀) • rankOne (γ k) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
      have hij := congr_fun (congr_fun hA_eq i) j
      rw [hij, matrix_sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, rankOne_apply]
  · -- Part 2: Linear entry reconstruction from `{quadForm H (γ k)}`.
    intro i j
    by_cases hij : i = j
    · subst hij
      let k0 : Fin N := e.symm (Sum.inl (i, i))
      refine ⟨fun k ↦ if k = k0 then 1 else 0, fun H hH ↦ ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hγk0 : γ k0 = baseDir (i, i) := by
        simp [γ, k0, γ_raw]
      rw [hγk0, quadForm_baseDir_eq H hH i i, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
    · let k_ij : Fin N := e.symm (Sum.inl (i, j))
      let k_ii : Fin N := e.symm (Sum.inl (i, i))
      let k_jj : Fin N := e.symm (Sum.inl (j, j))
      refine ⟨fun k ↦ (if k = k_ij then (1 : ℝ) else 0) +
          (if k = k_ii then -(1 / 2 : ℝ) else 0) +
          (if k = k_jj then -(1 / 2 : ℝ) else 0), fun H hH ↦ ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, one_mul]
      have hγ1 : γ k_ij = baseDir (i, j) := by simp [γ, k_ij, γ_raw]
      have hγ2 : γ k_ii = baseDir (i, i) := by simp [γ, k_ii, γ_raw]
      have hγ3 : γ k_jj = baseDir (j, j) := by simp [γ, k_jj, γ_raw]
      rw [hγ1, hγ2, hγ3, quadForm_baseDir_eq H hH i j, quadForm_baseDir_eq H hH i i,
        quadForm_baseDir_eq H hH j j, ite_eq_right_iff.2 fun h ↦ absurd h hij,
        ite_eq_left_iff.2 fun h ↦ absurd rfl h, ite_eq_left_iff.2 fun h ↦ absurd rfl h]
      ring

/-- Concrete nontrivial (`n = 2`) witnesses showing that `quadForm` attains a positive value on
the identity matrix and vanishes on an orthogonal rank-one matrix. -/
theorem quadForm_fin2_witness :
    quadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) (EuclideanSpace.single 0 1) = 1 ∧
    quadForm (rankOne (EuclideanSpace.single (0 : Fin 2) 1))
      (EuclideanSpace.single (1 : Fin 2) 1) = 0 := by
  constructor
  · simp [quadForm_eq, Matrix.one_apply, EuclideanSpace.single]
  · rw [quadForm_rankOne]
    simp [EuclideanSpace.single]

end TauCeti.PDE
end
