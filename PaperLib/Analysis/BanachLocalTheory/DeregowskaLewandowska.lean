module

public import PaperLib.Analysis.BanachLocalTheory.ChalmersLewicki

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Deręgowska–Lewandowska Upper Bound and Planar Maximal Projection Evaluation

This module proves the Deręgowska–Lewandowska universal bound on the maximal absolute projection
constant $\lambda(r)$ and evaluates the two-dimensional constant $\lambda(2, n) = \lambda(2) = 4/3$
for $n \ge 3$ with explicit separation witnesses:

1. **Deręgowska–Lewandowska upper bound** (`Matrix.gramAbsSum_le_deregowskaLewandowska`,
   `NormedSpace.maxRelProjConst_le_deregowskaLewandowska`,
   `NormedSpace.maxProjConst_le_deregowskaLewandowska`): finite-sum quartic-polynomial and
   4-tensor Cauchy–Schwarz proof that $\lambda(r) \le (r + \sqrt{r + 2}) / (1 + \sqrt{r + 2})$.
2. **Planar evaluations and separation witnesses** (`Matrix.equilateralTriangleFrame`,
   `NormedSpace.maxRelProjConst_two`, `NormedSpace.maxProjConst_two`,
   `Matrix.orthonormalZeroFrame`): exact evaluation $\lambda(2, n) = \lambda(2) = 4 / 3$ for
   $n \ge 3$ via the regular triangle frame and separation from the orthonormal-plus-zero frame.

## Main declarations

- `Matrix.gramAbsSum_le_deregowskaLewandowska`,
  `NormedSpace.maxRelProjConst_le_deregowskaLewandowska`,
  `NormedSpace.maxProjConst_le_deregowskaLewandowska`.
- `Matrix.equilateralTriangleFrame`, `Matrix.equilateralTriangleFrame_def`,
  `Matrix.equilateralTriangleFrame_mem_stiefelMatrixSet`,
  `Matrix.gramAbsSum_equilateralTriangleFrame`,
  `NormedSpace.maxRelProjConst_two`, `NormedSpace.maxProjConst_two`.
- `Matrix.orthonormalZeroFrame`, `Matrix.orthonormalZeroFrame_def`,
  `Matrix.orthonormalZeroFrame_mem_stiefelMatrixSet`,
  `Matrix.gramAbsSum_orthonormalZeroFrame_le_one`.

## References

* Hitesh Kumar, Bojan Mohar, Seyed Ahmad Mojallal, Shivaramakrishna Pragada, *Stability of
  maximal relative projection constants*, arXiv:2609.03200 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Matrix
open scoped BigOperators

/-! ### 1. Deręgowska–Lewandowska upper bound (`thm:deregowska-lewandowska`) -/

section DeregowskaLewandowska

private lemma deregowska_poly_ineq {r : ℕ} (hr : 1 ≤ r) (t : ℝ) (ht : |t| ≤ 1) :
    let s : ℝ := Real.sqrt ((r : ℝ) + 2)
    let t0 : ℝ := s⁻¹
    let c : ℝ := -(1 / (2 * t0 * (1 + t0) ^ 2))
    let b : ℝ := 1 / (2 * t0) - 2 * c * t0 ^ 2
    let a : ℝ := 1 - b - c
    |t| ≤ a + b * t ^ 2 + c * t ^ 4 := by
  intro s t0 c b a
  have hr2 : (3 : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hr 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht0_pos : 0 < t0 := inv_pos.mpr hs_pos
  have h1t0_pos : 0 < 1 + t0 := by positivity
  have hc_eq : -c = 1 / (2 * t0 * (1 + t0) ^ 2) := by simp [c]
  have hc_pos : 0 < -c := by rw [hc_eq]; positivity
  have hdiff : ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 - x =
      (-c) * (1 - x) * (x - t0) ^ 2 * (x + 2 * t0 + 1) := by
    intro x
    have h2 : 2 * t0 * (1 + t0) ^ 2 ≠ 0 := by positivity
    dsimp [a, b, c]
    field_simp
    ring
  have habs_nn : 0 ≤ |t| := abs_nonneg t
  have hle1 : 0 ≤ 1 - |t| := sub_nonneg.mpr ht
  have hpos3 : 0 ≤ |t| + 2 * t0 + 1 := by positivity
  have hprod : 0 ≤ (-c) * (1 - |t|) * (|t| - t0) ^ 2 * (|t| + 2 * t0 + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc_pos.le hle1) (sq_nonneg _)) hpos3
  have hres := hdiff |t|
  rw [sq_abs, show |t| ^ 4 = t ^ 4 from by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at hres
  linarith

private lemma sum_prod_four {α : Type*} [Fintype α] (f : α × α × α × α → ℝ) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f (a, b, c, d)) = ∑ p : α × α × α × α, f p := by
  simp only [Fintype.sum_prod_type]

private lemma sum_four_rearrange {α : Type*} [Fintype α]
    (σ : (α × α × α × α) ≃ (α × α × α × α)) (f g : α → α → α → α → ℝ)
    (hfg : ∀ p : α × α × α × α,
      f p.1 p.2.1 p.2.2.1 p.2.2.2 = g (σ p).1 (σ p).2.1 (σ p).2.2.1 (σ p).2.2.2) :
    (∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, f a b c d) =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α, g a b c d := by
  rw [sum_prod_four (fun p ↦ f p.1 p.2.1 p.2.2.1 p.2.2.2),
    sum_prod_four (fun p ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2)]
  calc ∑ p : α × α × α × α, f p.1 p.2.1 p.2.2.1 p.2.2.2
      = ∑ p : α × α × α × α, g (σ p).1 (σ p).2.1 (σ p).2.2.1 (σ p).2.2.2 :=
        Finset.sum_congr rfl fun p _ ↦ hfg p
    _ = ∑ q : α × α × α × α, g q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        Equiv.sum_comp σ fun q ↦ g q.1 q.2.1 q.2.2.1 q.2.2.2

private def perm23 {α : Type*} : (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.1, p.2.2.1, p.2.1, p.2.2.2)
  invFun p := (p.1, p.2.2.1, p.2.1, p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def perm24 {α : Type*} : (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.1, p.2.2.2, p.2.1, p.2.2.1)
  invFun p := (p.1, p.2.2.1, p.2.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def perm12_34 {α : Type*} : (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  invFun p := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def perm2413 {α : Type*} : (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.2.1, p.2.2.2, p.1, p.2.2.1)
  invFun p := (p.2.2.1, p.1, p.2.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def perm2314 {α : Type*} : (α × α × α × α) ≃ (α × α × α × α) where
  toFun p := (p.2.1, p.2.2.1, p.1, p.2.2.2)
  invFun p := (p.2.2.1, p.1, p.2.1, p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma deregowska_tensor_cauchy_schwarz {n r : ℕ} (hr : 1 ≤ r)
    {y : Fin n → ℝ} {u : Fin n → Fin r → ℝ}
    (hu_norm : ∀ i : Fin n, y i ≠ 0 → ∑ k : Fin r, u i k ^ 2 = 1) :
    let t : ℝ := ∑ i : Fin n, y i
    let Z : Fin r → Fin r → ℝ := fun a b ↦ ∑ i : Fin n, y i * u i a * u i b
    let Z0 : Fin r → Fin r → ℝ := fun a b ↦ Z a b - (t / r) * (if a = b then 1 else 0)
    let T : Fin r → Fin r → Fin r → Fin r → ℝ :=
      fun a b c d ↦ ∑ i : Fin n, y i * u i a * u i b * u i c * u i d
    3 * t ^ 2 / (r * ((r : ℝ) + 2)) + 6 / ((r : ℝ) + 4) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) ≤
      ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d ^ 2 := by
  intro t Z Z0 T
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hZ_symm : ∀ a b : Fin r, Z a b = Z b a := fun a b ↦
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hZ0_symm : ∀ a b : Fin r, Z0 a b = Z0 b a := fun a b ↦ by
    dsimp [Z0]; simp only [hZ_symm a b, eq_comm (a := a)]
  have hZ_tr : ∑ a : Fin r, Z a a = t := by
    calc ∑ a : Fin r, ∑ i : Fin n, y i * u i a * u i a
        = ∑ i : Fin n, y i * ∑ a : Fin r, u i a ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = t := Finset.sum_congr rfl fun i _ ↦ by
          by_cases hy : y i = 0
          · simp [hy]
          · rw [hu_norm i hy, mul_one]
  have hZ0_tr : ∑ a : Fin r, Z0 a a = 0 := by
    dsimp [Z0]
    simp only [Finset.sum_sub_distrib, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hZ_tr, mul_div_cancel₀ _ hr_pos.ne', sub_self]
  let δ : Fin r → Fin r → ℝ := fun a b ↦ if a = b then 1 else 0
  have hδ_symm : ∀ x y : Fin r, δ x y = δ y x := fun x y ↦ if_congr eq_comm rfl rfl
  let B : Fin r → Fin r → ℝ := fun a b ↦
    (3 * t / (r * ((r : ℝ) + 2))) * δ a b + (6 / ((r : ℝ) + 4)) * Z0 a b
  have hB_symm : ∀ a b : Fin r, B a b = B b a := fun a b ↦ by
    dsimp [B]; rw [hδ_symm a b, hZ0_symm a b]
  let Φ : Fin r → Fin r → Fin r → Fin r → ℝ := fun a b c d ↦
    (B a b * δ c d + B a c * δ b d + B a d * δ b c +
      δ a b * B c d + δ a c * B b d + δ a d * B b c) / 6
  have hΦ_symm₁₂ : ∀ a b c d, Φ a b c d = Φ b a c d := fun a b c d ↦ by
    dsimp [Φ]; rw [hB_symm a b, hδ_symm a b]; ring
  have hΦ_symm₁₃ : ∀ a b c d, Φ a b c d = Φ c b a d := fun a b c d ↦ by
    dsimp [Φ]; rw [hB_symm a b, hB_symm a c, hδ_symm b c, hδ_symm a b, hδ_symm a c,
      hB_symm b c]; ring
  have hΦ_symm₂₃ : ∀ a b c d, Φ a b c d = Φ a c b d := fun a b c d ↦ by
    dsimp [Φ]; rw [hB_symm b c, hδ_symm b c]; ring
  have hΦ_symm₂₄ : ∀ a b c d, Φ a b c d = Φ a d c b := fun a b c d ↦ by
    dsimp [Φ]; rw [hδ_symm c d, hB_symm b d, hδ_symm b d, hδ_symm b c, hB_symm c d,
      hB_symm b c]; ring
  have hT_Φ :
      (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d * Φ a b c d) =
        ∑ a : Fin r, ∑ b : Fin r, Z a b * B a b := by
    have hterm : ∀ i : Fin n, y i ≠ 0 →
        (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
          u i a * u i b * u i c * u i d * Φ a b c d) =
          ∑ a : Fin r, ∑ b : Fin r, u i a * u i b * B a b := by
      intro i hi
      have hcontract :
          (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
            u i a * u i b * u i c * u i d * (B a b * δ c d)) =
            ∑ a : Fin r, ∑ b : Fin r, u i a * u i b * B a b := by
        calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
              u i a * u i b * u i c * u i d * (B a b * δ c d)
            = ∑ a : Fin r, ∑ b : Fin r, (u i a * u i b * B a b) *
                ∑ c : Fin r, ∑ d : Fin r, u i c * u i d * δ c d := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun d _ ↦ by ring
          _ = ∑ a : Fin r, ∑ b : Fin r, (u i a * u i b * B a b) * ∑ c : Fin r, u i c ^ 2 := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                simp only [δ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
                  ↓reduceIte, sq]
          _ = ∑ a : Fin r, ∑ b : Fin r, u i a * u i b * B a b := by
                simp only [hu_norm i hi, mul_one]
      have hs2 :
          (∑ a, ∑ b, ∑ c, ∑ d, u i a * u i b * u i c * u i d * (B a c * δ b d)) =
            ∑ a, ∑ b, u i a * u i b * B a b :=
        (sum_four_rearrange perm23 _ (fun a b c d ↦ u i a * u i b * u i c * u i d * (B a b * δ c d))
          fun _ ↦ by dsimp [perm23]; ring).trans hcontract
      have hs3 :
          (∑ a, ∑ b, ∑ c, ∑ d, u i a * u i b * u i c * u i d * (B a d * δ b c)) =
            ∑ a, ∑ b, u i a * u i b * B a b :=
        (sum_four_rearrange perm24 _ (fun a b c d ↦ u i a * u i b * u i c * u i d * (B a b * δ c d))
          fun _ ↦ by dsimp [perm24]; ring).trans hcontract
      have hs4 :
          (∑ a, ∑ b, ∑ c, ∑ d, u i a * u i b * u i c * u i d * (δ a b * B c d)) =
            ∑ a, ∑ b, u i a * u i b * B a b :=
        (sum_four_rearrange perm12_34 _
          (fun a b c d ↦ u i a * u i b * u i c * u i d * (B a b * δ c d))
          fun _ ↦ by dsimp [perm12_34]; ring).trans hcontract
      have hs5 :
          (∑ a, ∑ b, ∑ c, ∑ d, u i a * u i b * u i c * u i d * (δ a c * B b d)) =
            ∑ a, ∑ b, u i a * u i b * B a b :=
        (sum_four_rearrange perm2413 _
          (fun a b c d ↦ u i a * u i b * u i c * u i d * (B a b * δ c d))
          fun _ ↦ by dsimp [perm2413]; ring).trans hcontract
      have hs6 :
          (∑ a, ∑ b, ∑ c, ∑ d, u i a * u i b * u i c * u i d * (δ a d * B b c)) =
            ∑ a, ∑ b, u i a * u i b * B a b :=
        (sum_four_rearrange perm2314 _
          (fun a b c d ↦ u i a * u i b * u i c * u i d * (B a b * δ c d))
          fun _ ↦ by dsimp [perm2314]; ring).trans hcontract
      dsimp [Φ]
      simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib, hcontract, hs2,
        hs3, hs4, hs5, hs6]
      ring
    calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d * Φ a b c d
        = ∑ p : Fin r × Fin r × Fin r × Fin r, ∑ i : Fin n,
            y i * (u i p.1 * u i p.2.1 * u i p.2.2.1 * u i p.2.2.2 *
              Φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
          rw [sum_prod_four (fun p ↦ T p.1 p.2.1 p.2.2.1 p.2.2.2 * Φ p.1 p.2.1 p.2.2.1 p.2.2.2)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [T, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n, y i *
            (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
              u i a * u i b * u i c * u i d * Φ a b c d) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← sum_prod_four (fun p ↦
            u i p.1 * u i p.2.1 * u i p.2.2.1 * u i p.2.2.2 * Φ p.1 p.2.1 p.2.2.1 p.2.2.2)]
      _ = ∑ i : Fin n, y i * ∑ a : Fin r, ∑ b : Fin r, u i a * u i b * B a b := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hy : y i = 0
          · simp [hy]
          · rw [hterm i hy]
      _ = ∑ a : Fin r, ∑ b : Fin r, Z a b * B a b := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Z, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hZB :
      (∑ a : Fin r, ∑ b : Fin r, Z a b * B a b) =
        3 * t ^ 2 / (r * ((r : ℝ) + 2)) +
          6 / ((r : ℝ) + 4) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) := by
    have hcross : ∑ a : Fin r, ∑ b : Fin r, δ a b * Z0 a b = 0 := by simp [δ, hZ0_tr]
    have hZ_eq (a b : Fin r) : Z a b = (t / r) * δ a b + Z0 a b := by dsimp [Z0, δ]; ring
    have hI2 : ∑ a : Fin r, ∑ b : Fin r, δ a b ^ 2 = (r : ℝ) := by simp [δ]
    calc ∑ a : Fin r, ∑ b : Fin r, Z a b * B a b
        = (3 * t ^ 2 / (r ^ 2 * ((r : ℝ) + 2))) * (∑ a : Fin r, ∑ b : Fin r, δ a b ^ 2) +
            (6 / ((r : ℝ) + 4)) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) +
            (3 * t / (r * ((r : ℝ) + 2)) + (t / r) * (6 / ((r : ℝ) + 4))) *
              (∑ a : Fin r, ∑ b : Fin r, δ a b * Z0 a b) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hZ_eq a b]; dsimp [B]; field_simp [hr_pos.ne']; ring
      _ = 3 * t ^ 2 / (r * ((r : ℝ) + 2)) +
            6 / ((r : ℝ) + 4) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) := by
          rw [hI2, hcross, mul_zero, add_zero]
          field_simp [hr_pos.ne']
  have hΦ_sq :
      (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, Φ a b c d ^ 2) =
        ∑ a : Fin r, ∑ b : Fin r, Z a b * B a b := by
    let trB : ℝ := ∑ c : Fin r, B c c
    have htrB : trB = 3 * t / ((r : ℝ) + 2) := by
      dsimp [trB, B, δ]
      simp only [Finset.sum_add_distrib, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hZ0_tr, mul_zero, add_zero]
      field_simp [hr_pos.ne']
    have hB_sq :
        (∑ a : Fin r, ∑ b : Fin r, B a b ^ 2) =
          9 * t ^ 2 / (r * ((r : ℝ) + 2) ^ 2) +
            36 / ((r : ℝ) + 4) ^ 2 * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) := by
      have hcross : ∑ a : Fin r, ∑ b : Fin r, δ a b * Z0 a b = 0 := by simp [δ, hZ0_tr]
      have hI2 : ∑ a : Fin r, ∑ b : Fin r, δ a b ^ 2 = (r : ℝ) := by simp [δ]
      calc ∑ a : Fin r, ∑ b : Fin r, B a b ^ 2
          = (9 * t ^ 2 / (r ^ 2 * ((r : ℝ) + 2) ^ 2)) * (∑ a : Fin r, ∑ b : Fin r, δ a b ^ 2) +
              (36 / ((r : ℝ) + 4) ^ 2) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) +
              (2 * (3 * t / (r * ((r : ℝ) + 2))) * (6 / ((r : ℝ) + 4))) *
                (∑ a : Fin r, ∑ b : Fin r, δ a b * Z0 a b) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            dsimp [B]; field_simp [hr_pos.ne']; ring
        _ = 9 * t ^ 2 / (r * ((r : ℝ) + 2) ^ 2) +
              36 / ((r : ℝ) + 4) ^ 2 * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) := by
            rw [hI2, hcross, mul_zero, add_zero]
            field_simp [hr_pos.ne']
    have hpair1 :
        (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, (B a b * δ c d) * Φ a b c d) =
          ((r : ℝ) + 4) / 6 * (∑ a : Fin r, ∑ b : Fin r, B a b ^ 2) + trB ^ 2 / 6 := by
      have hsum_cd : ∀ a b : Fin r, (∑ c : Fin r, ∑ d : Fin r, δ c d * (6 * Φ a b c d)) =
          ((r : ℝ) + 4) * B a b + trB * δ a b := fun a b ↦ by
        have h6 : ∀ c d : Fin r, δ c d * (6 * Φ a b c d) =
            B a b * (δ c d * δ c d) + B a c * (δ c d * δ b d) + B a d * (δ c d * δ b c) +
              δ a b * (δ c d * B c d) + δ a c * (δ c d * B b d) + δ a d * (δ c d * B b c) := by
          intro c d; dsimp [Φ]; ring
        simp_rw [h6, Finset.sum_add_distrib]
        have s1 : ∑ c : Fin r, ∑ d : Fin r, B a b * (δ c d * δ c d) = (r : ℝ) * B a b := by
          simp [δ, mul_comm]
        have s2 : ∑ c : Fin r, ∑ d : Fin r, B a c * (δ c d * δ b d) = B a b := by
          simp [δ, Finset.sum_ite_eq']
        have s3 : ∑ c : Fin r, ∑ d : Fin r, B a d * (δ c d * δ b c) = B a b := by
          simp [δ, Finset.sum_ite_eq]
        have s4 : ∑ c : Fin r, ∑ d : Fin r, δ a b * (δ c d * B c d) = trB * δ a b := by
          simp [δ, trB, mul_comm]
        have s5 : ∑ c : Fin r, ∑ d : Fin r, δ a c * (δ c d * B b d) = B a b := by
          simp [δ, hB_symm b a]
        have s6 : ∑ c : Fin r, ∑ d : Fin r, δ a d * (δ c d * B b c) = B a b := by
          simp [δ, hB_symm b a]
        rw [s1, s2, s3, s4, s5, s6]; ring
      calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, (B a b * δ c d) * Φ a b c d
          = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
              (B a b * (δ c d * (6 * Φ a b c d))) / 6 := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
        _ = (∑ a : Fin r, ∑ b : Fin r, B a b *
              ∑ c : Fin r, ∑ d : Fin r, δ c d * (6 * Φ a b c d)) / 6 := by
            simp_rw [← Finset.sum_div, Finset.mul_sum]
        _ = (∑ a : Fin r, ∑ b : Fin r, B a b * (((r : ℝ) + 4) * B a b + trB * δ a b)) / 6 := by
            refine congrArg (· / 6) (Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun b _ ↦ ?_)
            rw [hsum_cd a b]
        _ = ((r : ℝ) + 4) / 6 * (∑ a : Fin r, ∑ b : Fin r, B a b ^ 2) + trB ^ 2 / 6 := by
            have htr2 : ∑ a : Fin r, ∑ b : Fin r, B a b * (trB * δ a b) = trB ^ 2 := by
              calc ∑ a : Fin r, ∑ b : Fin r, B a b * (trB * δ a b)
                  = ∑ a : Fin r, B a a * trB := Finset.sum_congr rfl fun a _ ↦ by simp [δ]
                _ = trB ^ 2 := by rw [← Finset.sum_mul, sq]
            simp_rw [mul_add, Finset.sum_add_distrib, htr2]
            have hfac : ∑ a : Fin r, ∑ b : Fin r, B a b * (((r : ℝ) + 4) * B a b) =
                ((r : ℝ) + 4) * ∑ a : Fin r, ∑ b : Fin r, B a b ^ 2 := by
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
            rw [hfac]; ring
    have hp2 :
        (∑ a, ∑ b, ∑ c, ∑ d, (B a c * δ b d) * Φ a b c d) =
          ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d :=
      sum_four_rearrange perm23 _ _ fun p ↦ by
        dsimp [perm23]; rw [hΦ_symm₂₃ p.1 p.2.1 p.2.2.1 p.2.2.2]
    have hp3 :
        (∑ a, ∑ b, ∑ c, ∑ d, (B a d * δ b c) * Φ a b c d) =
          ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d :=
      sum_four_rearrange perm24 _ _ fun p ↦ by
        dsimp [perm24]
        rw [hΦ_symm₂₃ p.1 p.2.1 p.2.2.1 p.2.2.2, hΦ_symm₂₄ p.1 p.2.2.1 p.2.1 p.2.2.2]
    have hp4 :
        (∑ a, ∑ b, ∑ c, ∑ d, (δ a b * B c d) * Φ a b c d) =
          ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d :=
      sum_four_rearrange perm12_34 _ _ fun p ↦ by
        dsimp [perm12_34]
        rw [hΦ_symm₁₃ p.1 p.2.1 p.2.2.1 p.2.2.2, hΦ_symm₂₄ p.2.2.1 p.2.1 p.1 p.2.2.2,
          mul_comm (δ p.1 p.2.1)]
    have hp5 :
        (∑ a, ∑ b, ∑ c, ∑ d, (δ a c * B b d) * Φ a b c d) =
          ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d :=
      sum_four_rearrange perm2413 _ _ fun p ↦ by
        dsimp [perm2413]
        rw [hΦ_symm₁₂ p.1 p.2.1 p.2.2.1 p.2.2.2, hΦ_symm₂₃ p.2.1 p.1 p.2.2.1 p.2.2.2,
          hΦ_symm₂₄ p.2.1 p.2.2.1 p.1 p.2.2.2, mul_comm (δ p.1 p.2.2.1)]
    have hp6 :
        (∑ a, ∑ b, ∑ c, ∑ d, (δ a d * B b c) * Φ a b c d) =
          ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d :=
      sum_four_rearrange perm2314 _ _ fun p ↦ by
        dsimp [perm2314]
        rw [hΦ_symm₁₂ p.1 p.2.1 p.2.2.1 p.2.2.2, hΦ_symm₂₃ p.2.1 p.1 p.2.2.1 p.2.2.2,
          mul_comm (δ p.1 p.2.2.2)]
    have hsame :
        (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, Φ a b c d ^ 2) =
          ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, (B a b * δ c d) * Φ a b c d := by
      calc ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, Φ a b c d ^ 2
          = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r,
              ((B a b * δ c d + B a c * δ b d + B a d * δ b c +
                δ a b * B c d + δ a c * B b d + δ a d * B b c) * Φ a b c d) / 6 := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
            dsimp [Φ]; ring
        _ = ((∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d) +
              (∑ a, ∑ b, ∑ c, ∑ d, (B a c * δ b d) * Φ a b c d) +
              (∑ a, ∑ b, ∑ c, ∑ d, (B a d * δ b c) * Φ a b c d) +
              (∑ a, ∑ b, ∑ c, ∑ d, (δ a b * B c d) * Φ a b c d) +
              (∑ a, ∑ b, ∑ c, ∑ d, (δ a c * B b d) * Φ a b c d) +
              (∑ a, ∑ b, ∑ c, ∑ d, (δ a d * B b c) * Φ a b c d)) / 6 := by
            simp_rw [← Finset.sum_div, add_mul, Finset.sum_add_distrib]
        _ = ∑ a, ∑ b, ∑ c, ∑ d, (B a b * δ c d) * Φ a b c d := by
            rw [hp2, hp3, hp4, hp5, hp6]; ring
    rw [hsame, hpair1, hB_sq, htrB, hZB]
    field_simp [hr_pos.ne']
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r × Fin r × Fin r))
    (fun p ↦ T p.1 p.2.1 p.2.2.1 p.2.2.2) (fun p ↦ Φ p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hcs' :
      (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d * Φ a b c d) ^ 2 ≤
        (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d ^ 2) *
          (∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, Φ a b c d ^ 2) := by
    simpa only [Fintype.sum_prod_type] using hcs
  rw [hT_Φ, ← hΦ_sq] at hcs'
  set Sφ := ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, Φ a b c d ^ 2
  rw [← hZB, ← hΦ_sq]
  rcases eq_or_lt_of_le (show 0 ≤ Sφ by positivity) with h0 | hpos
  · rw [← h0]; positivity
  · rw [sq] at hcs'
    exact le_of_mul_le_mul_right hcs' hpos

private lemma deregowska_Z0_bound {n r : ℕ} (hr : 1 ≤ r) {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r)) {w : Fin n → ℝ} (hw : IsFeasibleWeight w) :
    let α : Fin n → ℝ := fun i ↦ ∑ k : Fin r, U i k ^ 2
    let u : Fin n → Fin r → ℝ := fun i k ↦ if α i = 0 then 0 else (Real.sqrt (α i))⁻¹ * U i k
    let y : Fin n → ℝ := fun i ↦ w i * Real.sqrt (α i)
    let t : ℝ := ∑ i : Fin n, y i
    let Z : Fin r → Fin r → ℝ := fun a b ↦ ∑ i : Fin n, y i * u i a * u i b
    let Z0 : Fin r → Fin r → ℝ := fun a b ↦ Z a b - (t / r) * (if a = b then 1 else 0)
    ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2 ≤ 1 - t ^ 2 / r := by
  intro α u y t Z Z0
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hgram : ∀ a b : Fin r, ∑ i : Fin n, U i a * U i b = if a = b then 1 else 0 := fun a b ↦ by
    have h := congr_fun (congr_fun (isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hα_nn : ∀ i : Fin n, 0 ≤ α i := fun i ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (U i k)
  have hα_sum : ∑ i : Fin n, α i = r := by
    calc ∑ i : Fin n, ∑ k : Fin r, U i k ^ 2 = ∑ k : Fin r, ∑ i : Fin n, U i k ^ 2 :=
          Finset.sum_comm
      _ = ∑ k : Fin r, 1 := Finset.sum_congr rfl fun k _ ↦ by simpa [sq] using hgram k k
      _ = r := by simp
  have hsqrt_u : ∀ i k, Real.sqrt (α i) * u i k = U i k := fun i k ↦ by
    dsimp [u]
    split_ifs with h0
    · have hUk : U i k = 0 := by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (U i j))).mp h0 k
          (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hterm
      simp [hUk]
    · have hs : Real.sqrt (α i) ≠ 0 := (Real.sqrt_pos.mpr ((hα_nn i).lt_of_ne' h0)).ne'
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hu_norm : ∀ i : Fin n, α i ≠ 0 → ∑ k : Fin r, u i k ^ 2 = 1 := fun i hi ↦ by
    calc ∑ k : Fin r, u i k ^ 2 = (α i)⁻¹ * ∑ k : Fin r, U i k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hu : u i k = (Real.sqrt (α i))⁻¹ * U i k := by simp [u, hi]
          rw [hu, mul_pow, inv_pow, Real.sq_sqrt (hα_nn i)]
      _ = (α i)⁻¹ * α i := rfl
      _ = 1 := inv_mul_cancel₀ hi
  let q : Fin n → ℝ := fun i ↦ ∑ a : Fin r, ∑ b : Fin r, Z0 a b * (u i a * u i b)
  have hZ0_sq_eq : (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) =
      ∑ i : Fin n, (w i - (t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * q i) := by
    have h1 : (∑ i : Fin n, w i * (Real.sqrt (α i) * q i)) =
        ∑ a : Fin r, ∑ b : Fin r, Z0 a b * Z a b := by
      calc ∑ i : Fin n, w i * (Real.sqrt (α i) * q i)
          = ∑ i : Fin n, y i * ∑ a : Fin r, ∑ b : Fin r, Z0 a b * (u i a * u i b) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [y, q]; ring
        _ = ∑ a : Fin r, ∑ b : Fin r, Z0 a b * Z a b := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp_rw [Z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : (∑ i : Fin n, ((t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * q i)) =
        ∑ a : Fin r, ∑ b : Fin r, Z0 a b * ((t / r) * (if a = b then 1 else 0)) := by
      calc ∑ i : Fin n, ((t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * q i)
          = ∑ i : Fin n, (t / r) * ∑ a : Fin r, ∑ b : Fin r, Z0 a b * (U i a * U i b) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [q, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            calc ((t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * (Z0 a b * (u i a * u i b)))
                = (t / r) * (Z0 a b * ((Real.sqrt (α i) * u i a) * (Real.sqrt (α i) * u i b))) := by
                    ring
              _ = (t / r) * (Z0 a b * (U i a * U i b)) := by rw [hsqrt_u i a, hsqrt_u i b]
        _ = ∑ a : Fin r, ∑ b : Fin r, Z0 a b * ((t / r) * ∑ i : Fin n, U i a * U i b) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ a : Fin r, ∑ b : Fin r, Z0 a b * ((t / r) * (if a = b then 1 else 0)) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hgram a b]
    calc ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2
        = ∑ a : Fin r, ∑ b : Fin r, Z0 a b * Z a b -
            ∑ a : Fin r, ∑ b : Fin r, Z0 a b * ((t / r) * (if a = b then 1 else 0)) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp [Z0]; ring
      _ = ∑ i : Fin n, w i * (Real.sqrt (α i) * q i) -
            ∑ i : Fin n, ((t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * q i) := by rw [h1, h2]
      _ = ∑ i : Fin n, (w i - (t / r) * Real.sqrt (α i)) * (Real.sqrt (α i) * q i) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hw_sq_sum : (∑ i : Fin n, (w i - (t / r) * Real.sqrt (α i)) ^ 2) = 1 - t ^ 2 / r := by
    calc ∑ i : Fin n, (w i - (t / r) * Real.sqrt (α i)) ^ 2
        = ∑ i : Fin n, w i ^ 2 - 2 * (t / r) * (∑ i : Fin n, w i * Real.sqrt (α i)) +
            (t / r) ^ 2 * (∑ i : Fin n, α i) := by
          simp_rw [sub_sq, mul_pow, Real.sq_sqrt (hα_nn _), Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
          have hmid : ∑ i : Fin n, 2 * w i * (t / r * Real.sqrt (α i)) =
              2 * (t / r) * ∑ i : Fin n, w i * Real.sqrt (α i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hlast : ∑ i : Fin n, (t / r) ^ 2 * α i = (t / r) ^ 2 * ∑ i : Fin n, α i := by
            rw [← Finset.mul_sum]
          rw [hmid, hlast]
      _ = 1 - 2 * (t / r) * t + (t / r) ^ 2 * r := by rw [hw.sum_sq, hα_sum]
      _ = 1 - t ^ 2 / r := by field_simp [hr_pos.ne']; ring
  have hq_sq_sum : (∑ i : Fin n, (Real.sqrt (α i) * q i) ^ 2) ≤
      ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2 := by
    have hqi : ∀ i : Fin n, α i ≠ 0 →
        q i ^ 2 ≤ ∑ a : Fin r, (∑ b : Fin r, Z0 a b * u i b) ^ 2 := fun i hi ↦ by
      have hcsi := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a ↦ u i a)
        (fun a ↦ ∑ b : Fin r, Z0 a b * u i b)
      have hq_rew : q i = ∑ a : Fin r, u i a * ∑ b : Fin r, Z0 a b * u i b := by
        dsimp [q]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [← hq_rew, hu_norm i hi, one_mul] at hcsi
      exact hcsi
    calc ∑ i : Fin n, (Real.sqrt (α i) * q i) ^ 2
        = ∑ i : Fin n, α i * q i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_pow, Real.sq_sqrt (hα_nn i)]
      _ ≤ ∑ i : Fin n, ∑ a : Fin r, α i * (∑ b : Fin r, Z0 a b * u i b) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Finset.mul_sum]
          by_cases h0 : α i = 0
          · simp [h0]
          · exact mul_le_mul_of_nonneg_left (hqi i h0) (hα_nn i)
      _ = ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r,
            Z0 a b * Z0 a c * ∑ i : Fin n, U i b * U i c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          calc ∑ i : Fin n, α i * (∑ b : Fin r, Z0 a b * u i b) ^ 2
              = ∑ i : Fin n, ∑ b : Fin r, ∑ c : Fin r,
                  Z0 a b * Z0 a c * ((Real.sqrt (α i) * u i b) * (Real.sqrt (α i) * u i c)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
                have hs : Real.sqrt (α i) * Real.sqrt (α i) = α i := Real.mul_self_sqrt (hα_nn i)
                calc α i * (Z0 a b * u i b * (Z0 a c * u i c))
                    = Z0 a b * Z0 a c * ((Real.sqrt (α i) * Real.sqrt (α i)) * u i b * u i c) := by
                      rw [hs]; ring
                  _ = _ := by ring
            _ = ∑ b : Fin r, ∑ c : Fin r, Z0 a b * Z0 a c * ∑ i : Fin n, U i b * U i c := by
                simp_rw [hsqrt_u]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum]
      _ = ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [hgram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ w i - (t / r) * Real.sqrt (α i)) (fun i ↦ Real.sqrt (α i) * q i)
  rw [← hZ0_sq_eq, hw_sq_sum] at hcs
  set SZ := ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2
  rcases eq_or_lt_of_le (show 0 ≤ SZ by positivity) with h0 | hpos
  · rw [← h0, ← hw_sq_sum]; positivity
  · rw [sq] at hcs
    exact le_of_mul_le_mul_right (hcs.trans (mul_le_mul_of_nonneg_left hq_sq_sum (by
      rw [← hw_sq_sum]; positivity))) hpos

private lemma deregowska_coeffs {r : ℕ} (hr : 1 ≤ r) :
    let s : ℝ := Real.sqrt ((r : ℝ) + 2)
    let t0 : ℝ := s⁻¹
    let c : ℝ := -(1 / (2 * t0 * (1 + t0) ^ 2))
    let b : ℝ := 1 / (2 * t0) - 2 * c * t0 ^ 2
    let a : ℝ := 1 - b - c
    let L : ℝ := ((r : ℝ) + s) / (1 + s)
    (r : ℝ) * a + b + 3 * c / ((r : ℝ) + 2) = L ∧
      0 ≤ b + 6 * c / ((r : ℝ) + 4) ∧ b + 6 * c / ((r : ℝ) + 4) ≤ L := by
  intro s t0 c b a L
  have hr_real : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht0_pos : 0 < t0 := inv_pos.mpr hs_pos
  have hs_sq : s ^ 2 = (r : ℝ) + 2 := Real.sq_sqrt (by positivity)
  have ht0_sq : t0 ^ 2 = ((r : ℝ) + 2)⁻¹ := by dsimp [t0]; rw [inv_pow, hs_sq]
  have hr_eq : (r : ℝ) = (1 - 2 * t0 ^ 2) / t0 ^ 2 := by
    rw [ht0_sq]; field_simp [show (r : ℝ) + 2 ≠ 0 by positivity]; ring
  have hr4_eq : (r : ℝ) + 4 = (1 + 2 * t0 ^ 2) / t0 ^ 2 := by
    rw [ht0_sq]; field_simp [show (r : ℝ) + 2 ≠ 0 by positivity]; ring
  have hL : L = (1 + 2 * t0) * (1 - t0) / (t0 * (1 + t0)) := by
    dsimp [L]; rw [show s = t0⁻¹ from (inv_inv s).symm, hr_eq]
    field_simp [ht0_pos.ne', show (1 + t0) ≠ 0 by positivity]
    ring
  have ht0_lt : t0 < 1 := by
    dsimp [t0, s]
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num; linarith)
  have ht0_sq_le : t0 ^ 2 ≤ 1 / 3 := by
    rw [ht0_sq, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hL, show 3 * c / ((r : ℝ) + 2) = 3 * c * t0 ^ 2 by rw [div_eq_mul_inv, ← ht0_sq]]
    dsimp [a, b, c]
    rw [hr_eq]
    field_simp [ht0_pos.ne', show (1 + t0) ≠ 0 by positivity]
    ring
  · have heq : b + 6 * c / ((r : ℝ) + 4) =
        (6 * t0 ^ 4 + 4 * t0 ^ 3 - t0 ^ 2 + 2 * t0 + 1) /
          (2 * t0 * (1 + t0) ^ 2 * (1 + 2 * t0 ^ 2)) := by
      dsimp [b, c]; rw [hr4_eq]
      field_simp [ht0_pos.ne', show (1 + t0) ≠ 0 by positivity,
        show (1 + 2 * t0 ^ 2) ≠ 0 by positivity]
      ring
    rw [heq]
    refine div_nonneg ?_ (by positivity)
    have hpoly : 0 ≤ 6 * t0 ^ 4 + 4 * t0 ^ 3 + t0 * (2 - t0) + 1 := by
      have : 0 ≤ t0 * (2 - t0) := mul_nonneg ht0_pos.le (by linarith only [ht0_lt])
      positivity
    linarith only [hpoly]
  · rw [hL]
    have hdiff_eq :
        (1 + 2 * t0) * (1 - t0) / (t0 * (1 + t0)) - (b + 6 * c / ((r : ℝ) + 4)) =
          (1 + 2 * t0 + 3 * t0 ^ 2 - 10 * t0 ^ 4 - 8 * t0 ^ 5) /
            (2 * t0 * (1 + t0) ^ 2 * (1 + 2 * t0 ^ 2)) := by
      dsimp [b, c]; rw [hr4_eq]
      field_simp [ht0_pos.ne', show (1 + t0) ≠ 0 by positivity,
        show (1 + 2 * t0 ^ 2) ≠ 0 by positivity]
      ring
    rw [← sub_nonneg, hdiff_eq]
    refine div_nonneg ?_ (by positivity)
    have h1 : 9 * t0 ^ 4 ≤ 1 := by nlinarith [ht0_sq_le, sq_nonneg t0]
    have h2 : 8 * t0 ^ 5 ≤ 2 * t0 := by
      have : 8 * t0 ^ 4 ≤ 2 := by nlinarith [ht0_sq_le, sq_nonneg t0]
      nlinarith [ht0_pos]
    have h3 : t0 ^ 4 ≤ 3 * t0 ^ 2 := by nlinarith [ht0_sq_le, sq_nonneg t0]
    linarith only [h1, h2, h3]

/-- **Deręgowska–Lewandowska bound (Gram-sum form).** For every `r ≥ 1`, `U ∈ stiefelMatrixSet`,
and feasible weight `w`, `gramAbsSum U w ≤ (r + √(r + 2)) / (1 + √(r + 2))`. -/
theorem Matrix.gramAbsSum_le_deregowskaLewandowska {r n : ℕ} (hr : 1 ≤ r)
    {U : Matrix (Fin n) (Fin r) ℝ} (hU : U ∈ stiefelMatrixSet (Fin n) (Fin r))
    {w : Fin n → ℝ} (hw : IsFeasibleWeight w) :
    gramAbsSum U w ≤ ((r : ℝ) + Real.sqrt ((r : ℝ) + 2)) / (1 + Real.sqrt ((r : ℝ) + 2)) := by
  let α : Fin n → ℝ := fun i ↦ ∑ k : Fin r, U i k ^ 2
  let u : Fin n → Fin r → ℝ := fun i k ↦ if α i = 0 then 0 else (Real.sqrt (α i))⁻¹ * U i k
  let y : Fin n → ℝ := fun i ↦ w i * Real.sqrt (α i)
  have hα_nn : ∀ i : Fin n, 0 ≤ α i := fun i ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (U i k)
  have hy_nn : ∀ i : Fin n, 0 ≤ y i := fun i ↦ mul_nonneg (hw.nonneg i) (Real.sqrt_nonneg _)
  have hu_eq : ∀ (i : Fin n), α i ≠ 0 → ∀ k : Fin r, u i k = (Real.sqrt (α i))⁻¹ * U i k :=
    fun i hi k ↦ by simp [u, hi]
  have hu_norm_le : ∀ i : Fin n, ∑ k : Fin r, u i k ^ 2 ≤ 1 := fun i ↦ by
    by_cases h0 : α i = 0
    · simp [u, h0]
    · refine le_of_eq ?_
      calc ∑ k : Fin r, u i k ^ 2 = (α i)⁻¹ * α i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hu_eq i h0 k, mul_pow, inv_pow, Real.sq_sqrt (hα_nn i)]
        _ = 1 := inv_mul_cancel₀ h0
  have hu_norm : ∀ i : Fin n, y i ≠ 0 → ∑ k : Fin r, u i k ^ 2 = 1 := fun i hi ↦ by
    have hα_ne : α i ≠ 0 := fun h0 ↦ hi (by simp [y, h0])
    calc ∑ k : Fin r, u i k ^ 2 = (α i)⁻¹ * ∑ k : Fin r, U i k ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hu_eq i hα_ne k, mul_pow, inv_pow, Real.sq_sqrt (hα_nn i)]
      _ = 1 := inv_mul_cancel₀ hα_ne
  have hu_cs : ∀ i j : Fin n, |∑ k : Fin r, u i k * u j k| ≤ 1 := fun i j ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ u i k) (fun k ↦ u j k)
    have hsq1 : (∑ k : Fin r, u i k * u j k) ^ 2 ≤ 1 :=
      hcs.trans ((mul_le_mul (hu_norm_le i) (hu_norm_le j)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul 1))
    nlinarith [sq_abs (∑ k : Fin r, u i k * u j k), abs_nonneg (∑ k : Fin r, u i k * u j k)]
  have hgram_eq : gramAbsSum U w =
      ∑ i : Fin n, ∑ j : Fin n, y i * y j * |∑ k : Fin r, u i k * u j k| := by
    rw [gramAbsSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi0 : α i = 0
    · have hUi : ∀ k, U i k = 0 := fun k ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (U i m)).mp hi0 k
          (Finset.mem_univ k))
      simp [y, hi0, hUi]
    · by_cases hj0 : α j = 0
      · have hUj : ∀ k, U j k = 0 := fun k ↦ sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg (U j m)).mp hj0 k
            (Finset.mem_univ k))
        simp [y, hj0, hUj]
      · have hsi : Real.sqrt (α i) ≠ 0 := (Real.sqrt_pos.mpr ((hα_nn i).lt_of_ne' hi0)).ne'
        have hsj : Real.sqrt (α j) ≠ 0 := (Real.sqrt_pos.mpr ((hα_nn j).lt_of_ne' hj0)).ne'
        have hsum_eq : ∑ k : Fin r, u i k * u j k =
            (Real.sqrt (α i))⁻¹ * (Real.sqrt (α j))⁻¹ * ∑ k : Fin r, U i k * U j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hu_eq i hi0 k, hu_eq j hj0 k]; ring
        rw [hsum_eq, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        dsimp [y]
        calc w i * w j * |∑ k : Fin r, U i k * U j k|
            = (w i * Real.sqrt (α i)) * (w j * Real.sqrt (α j)) *
                ((Real.sqrt (α i))⁻¹ * (Real.sqrt (α j))⁻¹ * |∑ k : Fin r, U i k * U j k|) := by
              field_simp [hsi, hsj]
          _ = _ := by ring
  let s : ℝ := Real.sqrt ((r : ℝ) + 2)
  let t0 : ℝ := s⁻¹
  let c : ℝ := -(1 / (2 * t0 * (1 + t0) ^ 2))
  let b : ℝ := 1 / (2 * t0) - 2 * c * t0 ^ 2
  let a : ℝ := 1 - b - c
  let t : ℝ := ∑ i : Fin n, y i
  let Z : Fin r → Fin r → ℝ := fun p q ↦ ∑ i : Fin n, y i * u i p * u i q
  let Z0 : Fin r → Fin r → ℝ := fun p q ↦ Z p q - (t / r) * (if p = q then 1 else 0)
  let T : Fin r → Fin r → Fin r → Fin r → ℝ :=
    fun p q k l ↦ ∑ i : Fin n, y i * u i p * u i q * u i k * u i l
  have hpoly_sum :
      gramAbsSum U w ≤
        a * t ^ 2 + b * (∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2) +
          c * (∑ p : Fin r, ∑ q : Fin r, ∑ k : Fin r, ∑ l : Fin r, T p q k l ^ 2) := by
    have hZ_norm :
        (∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 2) =
          ∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2 := Eq.symm <| by
      calc ∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2
          = ∑ pq : Fin r × Fin r, ∑ ij : Fin n × Fin n,
              (y ij.1 * u ij.1 pq.1 * u ij.1 pq.2) * (y ij.2 * u ij.2 pq.1 * u ij.2 pq.2) := by
            rw [← Fintype.sum_prod_type']
            refine Finset.sum_congr rfl fun pq _ ↦ ?_
            simp only [Z, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
        _ = ∑ ij : Fin n × Fin n, ∑ pq : Fin r × Fin r,
              (y ij.1 * u ij.1 pq.1 * u ij.1 pq.2) * (y ij.2 * u ij.2 pq.1 * u ij.2 pq.2) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 2 := by
            simp_rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have hT_norm :
        (∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 4) =
          ∑ p : Fin r, ∑ q : Fin r, ∑ k : Fin r, ∑ l : Fin r, T p q k l ^ 2 := Eq.symm <| by
      calc ∑ p : Fin r, ∑ q : Fin r, ∑ k : Fin r, ∑ l : Fin r, T p q k l ^ 2
          = ∑ pqkl : Fin r × Fin r × Fin r × Fin r, ∑ ij : Fin n × Fin n,
              (y ij.1 * u ij.1 pqkl.1 * u ij.1 pqkl.2.1 * u ij.1 pqkl.2.2.1 * u ij.1 pqkl.2.2.2) *
                (y ij.2 * u ij.2 pqkl.1 * u ij.2 pqkl.2.1 * u ij.2 pqkl.2.2.1 *
                  u ij.2 pqkl.2.2.2) := by
            rw [sum_prod_four (fun pqkl ↦ T pqkl.1 pqkl.2.1 pqkl.2.2.1 pqkl.2.2.2 ^ 2)]
            refine Finset.sum_congr rfl fun pqkl _ ↦ ?_
            simp only [T, sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
        _ = ∑ ij : Fin n × Fin n, ∑ pqkl : Fin r × Fin r × Fin r × Fin r,
              (y ij.1 * u ij.1 pqkl.1 * u ij.1 pqkl.2.1 * u ij.1 pqkl.2.2.1 * u ij.1 pqkl.2.2.2) *
                (y ij.2 * u ij.2 pqkl.1 * u ij.2 pqkl.2.1 * u ij.2 pqkl.2.2.1 *
                  u ij.2 pqkl.2.2.2) :=
            Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 4 := by
            simp_rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq]
            simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hgram_eq, ← hZ_norm, ← hT_norm]
    calc ∑ i : Fin n, ∑ j : Fin n, y i * y j * |∑ k : Fin r, u i k * u j k|
        ≤ ∑ i : Fin n, ∑ j : Fin n, y i * y j *
            (a + b * (∑ k : Fin r, u i k * u j k) ^ 2 + c * (∑ k : Fin r, u i k * u j k) ^ 4) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (deregowska_poly_ineq hr _ (hu_cs i j))
              (mul_nonneg (hy_nn i) (hy_nn j))
      _ = a * t ^ 2 +
            b * (∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 2) +
            c * (∑ i : Fin n, ∑ j : Fin n, y i * y j * (∑ k : Fin r, u i k * u j k) ^ 4) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have ht2 : ∑ i : Fin n, ∑ j : Fin n, y i * y j * a = a * t ^ 2 := by
            simp only [t, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          rw [ht2]
          congr 1
          · congr 1
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          · simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ_pyth : (∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2) =
      t ^ 2 / r + ∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2 := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hZ_tr : ∑ p : Fin r, Z p p = t := by
      calc ∑ p : Fin r, ∑ i : Fin n, y i * u i p * u i p
          = ∑ i : Fin n, y i * ∑ p : Fin r, u i p ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = t := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hy : y i = 0
            · simp [hy]
            · rw [hu_norm i hy, mul_one]
    have hZ0_tr : ∑ p : Fin r, Z0 p p = 0 := by
      dsimp [Z0]
      simp [Finset.sum_sub_distrib, hZ_tr, mul_div_cancel₀ _ hr_pos.ne']
    have hcross : ∑ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) * Z0 p q = 0 := by
      simp [hZ0_tr]
    have hI2 : ∑ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) ^ 2 = (r : ℝ) := by
      simp
    calc ∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2
        = (t / r) ^ 2 * (∑ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) ^ 2) +
            2 * (t / r) * (∑ p : Fin r, ∑ q : Fin r, (if p = q then (1 : ℝ) else 0) * Z0 p q) +
            ∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2 := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp [Z0]; ring
      _ = t ^ 2 / r + ∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2 := by
          rw [hI2, hcross, mul_zero, add_zero]
          field_simp [hr_pos.ne']
  have hT_cs := deregowska_tensor_cauchy_schwarz hr hu_norm
  have hZ0_le := deregowska_Z0_bound hr hU hw
  change 3 * t ^ 2 / (r * ((r : ℝ) + 2)) +
      6 / ((r : ℝ) + 4) * (∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2) ≤
    ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, ∑ d : Fin r, T a b c d ^ 2 at hT_cs
  change ∑ a : Fin r, ∑ b : Fin r, Z0 a b ^ 2 ≤ 1 - t ^ 2 / r at hZ0_le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast Nat.add_pos_left hr 2)
  have ht0_pos : 0 < t0 := inv_pos.mpr hs_pos
  have hc_neg : c ≤ 0 := by dsimp [c]; exact neg_nonpos.mpr (by positivity)
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  set L : ℝ := ((r : ℝ) + s) / (1 + s)
  obtain ⟨hcoeff1, hcoeff2_nn, hcoeff2_le⟩ := deregowska_coeffs hr
  have hSZ_nn : 0 ≤ ∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2 := by positivity
  have hrem_nn : 0 ≤ 1 - t ^ 2 / r := hSZ_nn.trans hZ0_le
  have hsplit :
      gramAbsSum U w ≤
        ((r : ℝ) * a + b + 3 * c / ((r : ℝ) + 2)) * (t ^ 2 / r) +
          (b + 6 * c / ((r : ℝ) + 4)) * (∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2) := by
    have hc_mul := mul_le_mul_of_nonpos_left hT_cs hc_neg
    have h1 := hpoly_sum.trans (add_le_add_right hc_mul
      (a * t ^ 2 + b * ∑ p : Fin r, ∑ q : Fin r, Z p q ^ 2))
    rw [hZ_pyth] at h1
    refine h1.trans_eq ?_
    field_simp [hr_pos.ne']
    ring
  calc gramAbsSum U w
      ≤ L * (t ^ 2 / r) + (b + 6 * c / ((r : ℝ) + 4)) * (∑ p : Fin r, ∑ q : Fin r, Z0 p q ^ 2) := by
        rwa [hcoeff1] at hsplit
    _ ≤ L * (t ^ 2 / r) + L * (1 - t ^ 2 / r) := by
        gcongr
    _ = L := by ring

/-- **Deręgowska–Lewandowska bound (relative form).** For integers `1 ≤ r ≤ n`,
`NormedSpace.maxRelProjConst r n ≤ (r + √(r + 2)) / (1 + √(r + 2))`. -/
theorem NormedSpace.maxRelProjConst_le_deregowskaLewandowska {r n : ℕ} (hr : 1 ≤ r)
    (hrn : r ≤ n) :
    maxRelProjConst r n ≤ ((r : ℝ) + Real.sqrt ((r : ℝ) + 2)) / (1 + Real.sqrt ((r : ℝ) + 2)) := by
  obtain ⟨U, hU, w, hw, hmax⟩ :=
    Matrix.exists_stiefel_feasibleWeight_attaining_maxRelProjConst hr hrn
  rw [← hmax]
  exact Matrix.gramAbsSum_le_deregowskaLewandowska hr hU hw

/-- **Deręgowska–Lewandowska bound (absolute form).** For every integer `r ≥ 1`,
`NormedSpace.maxProjConst r ≤ (r + √(r + 2)) / (1 + √(r + 2))`. -/
theorem NormedSpace.maxProjConst_le_deregowskaLewandowska {r : ℕ} (hr : 1 ≤ r) :
    maxProjConst r ≤ ((r : ℝ) + Real.sqrt ((r : ℝ) + 2)) / (1 + Real.sqrt ((r : ℝ) + 2)) := by
  refine (isLUB_maxRelProjConst hr).2 ?_
  rintro _ ⟨⟨n, hn⟩, -, rfl⟩
  exact maxRelProjConst_le_deregowskaLewandowska hr hn

end DeregowskaLewandowska

/-! ### 2. Planar evaluations and witnesses (`prop:maximal-proj-witnesses`) -/

section PlanarWitnesses

/-- The regular triangle orthonormal frame in `ℝ^{3 × 2}` with rows
`√(2/3) * (cos(2πk/3), sin(2πk/3))` for `k = 0, 1, 2`. -/
noncomputable def Matrix.equilateralTriangleFrame : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (2 / 3) *
    if j = 0 then Real.cos (2 * Real.pi * ((i : ℕ) : ℝ) / 3)
    else Real.sin (2 * Real.pi * ((i : ℕ) : ℝ) / 3)

/-- Definitional expansion of `Matrix.equilateralTriangleFrame`. -/
theorem Matrix.equilateralTriangleFrame_def :
    Matrix.equilateralTriangleFrame =
      Matrix.of fun (i : Fin 3) (j : Fin 2) ↦ Real.sqrt (2 / 3) *
        if j = 0 then Real.cos (2 * Real.pi * ((i : ℕ) : ℝ) / 3)
        else Real.sin (2 * Real.pi * ((i : ℕ) : ℝ) / 3) :=
  rfl

private lemma equilateralTriangleFrame_entry (i : Fin 3) (j : Fin 2) :
    Matrix.equilateralTriangleFrame i j =
      if j = 0 then (if i = 0 then Real.sqrt (2 / 3) else -Real.sqrt (1 / 6))
      else (if i = 0 then 0 else if i = 1 then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) := by
  rw [Matrix.equilateralTriangleFrame_def, Matrix.of_apply]
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos4 : Real.cos (2 * Real.pi * 2 / 3) = -1 / 2 := by
    rw [show (2 * Real.pi * 2 / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]; ring
  have hsin4 : Real.sin (2 * Real.pi * 2 / 3) = -(Real.sqrt 3 / 2) := by
    rw [show (2 * Real.pi * 2 / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_three]; ring
  have hsq6 : Real.sqrt (2 / 3) * (1 / 2) = Real.sqrt (1 / 6) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hsq2 : Real.sqrt (2 / 3) * (Real.sqrt 3 / 2) = Real.sqrt (1 / 2) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl
  · simp
  · simp
  · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    change Real.sqrt (2 / 3) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = -Real.sqrt (1 / 6)
    rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = 2 * Real.pi / 3 by norm_num, hcos2]
    linarith [hsq6]
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    change Real.sqrt (2 / 3) * Real.sin (2 * Real.pi * ((1 : ℕ) : ℝ) / 3) = Real.sqrt (1 / 2)
    rw [show (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = 2 * Real.pi / 3 by norm_num, hsin2, hsq2]
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    change Real.sqrt (2 / 3) * Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = -Real.sqrt (1 / 6)
    rw [show (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = 2 * Real.pi * 2 / 3 by norm_num, hcos4]
    linarith [hsq6]
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change Real.sqrt (2 / 3) * Real.sin (2 * Real.pi * ((2 : ℕ) : ℝ) / 3) = -Real.sqrt (1 / 2)
    rw [show (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = 2 * Real.pi * 2 / 3 by norm_num, hsin4]
    linarith [hsq2]

private lemma equilateralTriangleFrame_row_inner (i j : Fin 3) :
    ∑ k : Fin 2, Matrix.equilateralTriangleFrame i k * Matrix.equilateralTriangleFrame j k =
      if i = j then 2 / 3 else -1 / 3 := by
  have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have h16 : Real.sqrt (1 / 6) * Real.sqrt (1 / 6) = 1 / 6 := Real.mul_self_sqrt (by norm_num)
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hcross : Real.sqrt (2 / 3) * Real.sqrt (1 / 6) = 1 / 3 := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hcross' : Real.sqrt (1 / 6) * Real.sqrt (2 / 3) = 1 / 3 := (mul_comm _ _).trans hcross
  simp at h23 h16 h12 hcross hcross'
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_two, equilateralTriangleFrame_entry] <;>
    linarith [h23, h16, h12, hcross, hcross']

/-- `Matrix.equilateralTriangleFrame` has orthonormal columns. -/
theorem Matrix.equilateralTriangleFrame_mem_stiefelMatrixSet :
    Matrix.equilateralTriangleFrame ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext a b
  have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have h16 : Real.sqrt (1 / 6) * Real.sqrt (1 / 6) = 1 / 6 := Real.mul_self_sqrt (by norm_num)
  have h12 : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have h23_12 : Real.sqrt (2 / 3) * Real.sqrt (1 / 2) = Real.sqrt (1 / 3) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  have h16_12 : Real.sqrt (1 / 6) * Real.sqrt (1 / 2) = Real.sqrt (1 / 12) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num)]; norm_num
  simp at h23 h16 h12 h23_12 h16_12
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      equilateralTriangleFrame_entry] <;>
    linarith [h23, h16, h12, h23_12, h16_12]

/-- Exact evaluation `gramAbsSum equilateralTriangleFrame (fun _ ↦ 1 / √3) = 4 / 3`. -/
theorem Matrix.gramAbsSum_equilateralTriangleFrame :
    let w : Fin 3 → ℝ := fun _ ↦ (Real.sqrt 3)⁻¹
    IsFeasibleWeight w ∧ gramAbsSum Matrix.equilateralTriangleFrame w = 4 / 3 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3_inv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3, one_div]
  refine ⟨⟨fun _ ↦ by positivity, ?_⟩, ?_⟩
  · simp [dotProduct, h3_inv]
  · rw [gramAbsSum_def]
    simp_rw [equilateralTriangleFrame_row_inner, Fin.sum_univ_three]
    have hmul : ∀ a : ℝ, (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ * a = a / 3 := fun a ↦ by
      rw [h3_inv]; ring
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, hmul]
    norm_num

/-- **Exact evaluation `maxRelProjConst 2 n = 4 / 3` for all `n ≥ 3`.** -/
theorem NormedSpace.maxRelProjConst_two {n : ℕ} (hn : 3 ≤ n) :
    maxRelProjConst 2 n = 4 / 3 := by
  obtain ⟨hw, hval⟩ := Matrix.gramAbsSum_equilateralTriangleFrame
  have hlow3 : 4 / 3 ≤ maxRelProjConst 2 3 :=
    hval ▸ Matrix.gramAbsSum_le_maxRelProjConst (by decide) (by decide)
      Matrix.equilateralTriangleFrame_mem_stiefelMatrixSet hw
  have hlow : 4 / 3 ≤ maxRelProjConst 2 n :=
    hlow3.trans (maxRelProjConst_mono (by decide) hn)
  have hup_dl := maxProjConst_le_deregowskaLewandowska (r := 2) (by decide)
  have h43 : ((2 : ℕ) + Real.sqrt ((2 : ℕ) + 2)) / (1 + Real.sqrt ((2 : ℕ) + 2)) = 4 / 3 := by
    rw [show ((2 : ℕ) : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hup : maxRelProjConst 2 n ≤ 4 / 3 :=
    (maxRelProjConst_le_maxProjConst (by omega)).trans (h43 ▸ hup_dl)
  exact le_antisymm hup hlow

/-- **Grünbaum–Chalmers–Lewicki evaluation:** `maxProjConst 2 = 4 / 3`. -/
theorem NormedSpace.maxProjConst_two : maxProjConst 2 = 4 / 3 := by
  have hlow : 4 / 3 ≤ maxProjConst 2 :=
    (maxRelProjConst_two (n := 3) le_rfl).symm.trans_le
      (maxRelProjConst_le_maxProjConst (by decide))
  have hup_dl := maxProjConst_le_deregowskaLewandowska (r := 2) (by decide)
  have h43 : ((2 : ℕ) + Real.sqrt ((2 : ℕ) + 2)) / (1 + Real.sqrt ((2 : ℕ) + 2)) = 4 / 3 := by
    rw [show ((2 : ℕ) : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact le_antisymm (h43 ▸ hup_dl) hlow

/-- The standard orthonormal-plus-zero frame `[e₀, e₁, 0]ᵀ ∈ ℝ^{3 × 2}`. -/
def Matrix.orthonormalZeroFrame : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Definitional expansion of `Matrix.orthonormalZeroFrame`. -/
theorem Matrix.orthonormalZeroFrame_def :
    Matrix.orthonormalZeroFrame = Matrix.of fun i j ↦ if i.val = j.val then 1 else 0 :=
  rfl

/-- `Matrix.orthonormalZeroFrame` lies in `stiefelMatrixSet (Fin 3) (Fin 2)`. -/
theorem Matrix.orthonormalZeroFrame_mem_stiefelMatrixSet :
    Matrix.orthonormalZeroFrame ∈ stiefelMatrixSet (Fin 3) (Fin 2) := by
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.orthonormalZeroFrame_def, Matrix.mul_apply,
    Fin.sum_univ_three]

/-- Negative separation witness: `Matrix.orthonormalZeroFrame` satisfies
`gramAbsSum orthonormalZeroFrame w ≤ 1 < 4 / 3` for every feasible weight vector `w`. -/
theorem Matrix.gramAbsSum_orthonormalZeroFrame_le_one {w : Fin 3 → ℝ} (hw : IsFeasibleWeight w) :
    gramAbsSum Matrix.orthonormalZeroFrame w ≤ 1 ∧
      gramAbsSum Matrix.orthonormalZeroFrame w < 4 / 3 := by
  have heval : gramAbsSum Matrix.orthonormalZeroFrame w = w 0 ^ 2 + w 1 ^ 2 := by
    rw [gramAbsSum_def]
    simp [Matrix.orthonormalZeroFrame_def, Fin.sum_univ_three, Fin.sum_univ_two, sq]
  have hle : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
    have hsum := hw.sum_sq
    rw [Fin.sum_univ_three] at hsum
    nlinarith [sq_nonneg (w 2)]
  rw [heval]
  exact ⟨hle, hle.trans_lt (by norm_num)⟩

end PlanarWitnesses
