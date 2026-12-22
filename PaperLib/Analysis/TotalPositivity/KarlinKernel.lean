module

public import PaperLib.Analysis.TotalPositivity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Karlin's Pólya Frequency Function and Power-Difference Determinant Signs

Karlin's (1964) one-sided Pólya frequency function $\Omega(x) = x e^{-x} \mathbf{1}_{x > 0}$
(`Real.karlinOmega`), power-difference matrices `Matrix.rpowSubMatrix` with entries
`(x i - y j) ^ α`, Karlin kernel matrices `Matrix.karlinOmegaMatrix` with entries
`(Real.karlinOmega (x i - y j)) ^ α`, their diagonal-scaling equivalence when `∀ i j, y j < x i`,
and Khare's (2020) exact determinant sign theorem via iterated 1D interval integration and the
fundamental theorem of calculus.

## Main declarations

* Karlin's function: `Real.karlinOmega`, `Real.karlinOmega_def`, `Real.karlinOmega_of_pos`,
  `Real.karlinOmega_of_nonpos`, `Real.karlinOmega_nonneg`, `Real.karlinOmega_pos_of_pos`
* Power-difference and Karlin kernel matrices: `Matrix.rpowSubMatrix`, `Matrix.rpowSubMatrix_def`,
  `Matrix.rpowSubMatrix_apply`, `Matrix.rpowSubMatrix_submatrix`, `Matrix.karlinOmegaMatrix`,
  `Matrix.karlinOmegaMatrix_def`, `Matrix.karlinOmegaMatrix_apply`,
  `Matrix.karlinOmegaMatrix_submatrix`,
  `Matrix.karlinOmegaMatrix_eq_diagonal_mul_rpowSubMatrix_mul_diagonal`
* Exact determinant signs and total positivity thresholds:
  `Matrix.det_rpowSubMatrix_eq_zero_of_nat`, `Matrix.prod_mul_det_rpowSubMatrix_pos`,
  `Matrix.det_rpowSubMatrix_pos_of_gt`, `Matrix.det_rpowSubMatrix_neg_of_mem_Ioo`,
  `Matrix.isTotallyPositive_rpowSubMatrix_of_gt`,
  `Matrix.isTotallyPositive_karlinOmegaMatrix_of_gt`,
  `Matrix.not_isTotallyNonnegOfOrder_karlinOmegaMatrix`,
  `Matrix.karlinOmegaMatrix_isTotallyPositiveOfOrder_pred_and_det_neg`,
  `Matrix.exists_isTotallyPositiveOfOrder_pred_and_det_neg`,
  `Matrix.exists_isTotallyPositiveOfOrder_pred_and_det_neg_of_two_le`
* Concrete `Fin 3` witnesses:
  `Matrix.karlinOmegaMatrix_half_finThree_isTotallyPositiveOfOrder_two_and_det_neg`,
  `Matrix.karlinOmegaMatrix_three_halves_finThree_isTotallyPositive`

## Source correspondence

* S. Karlin (1964), *Total positivity, absorption probabilities and applications*,
  *Trans. Amer. Math. Soc.* **111** (1964), 33–107 (and *Total Positivity*, Vol. I,
  Stanford Univ. Press, 1968).
* A. Khare (2020), *Critical exponents for total positivity, individual kernel encoders,
  and the Jain–Karlin–Schoenberg kernel*.

## References

* Projesh Nath Choudhury, *Characterizing total positivity: Single vector tests via linear
  complementarity, sign non‐reversal and variation diminution*, arXiv:2103.05624 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Real

/-! ### 1. Karlin's Pólya frequency function `Ω(x) = x * exp (-x)` -/

section KarlinOmega

/-- Karlin's Pólya frequency function `Ω(x) = x * exp (-x)` for `0 < x` and `0` for `x ≤ 0`. -/
noncomputable def karlinOmega (x : ℝ) : ℝ :=
  if 0 < x then x * Real.exp (-x) else 0

theorem karlinOmega_def (x : ℝ) :
    karlinOmega x = if 0 < x then x * Real.exp (-x) else 0 := rfl

@[simp]
theorem karlinOmega_of_pos {x : ℝ} (hx : 0 < x) :
    karlinOmega x = x * Real.exp (-x) := by simp [karlinOmega_def, hx]

@[simp]
theorem karlinOmega_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    karlinOmega x = 0 := by simp [karlinOmega_def, hx]

/-- `Real.karlinOmega` is nonnegative on all of `ℝ`. -/
theorem karlinOmega_nonneg (x : ℝ) : 0 ≤ karlinOmega x := by
  rw [karlinOmega_def]
  split_ifs with hx
  · exact mul_nonneg hx.le (Real.exp_pos _).le
  · exact le_rfl

/-- `Real.karlinOmega x` is strictly positive whenever `0 < x`. -/
theorem karlinOmega_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < karlinOmega x := by
  rw [karlinOmega_of_pos hx]
  exact mul_pos hx (Real.exp_pos _)

end KarlinOmega

end Real

namespace Matrix

/-! ### 2. Power-difference and Karlin kernel matrices -/

section KernelDefs

/-- The `k × k` power-difference matrix `((x i - y j) ^ α)`. -/
noncomputable def rpowSubMatrix {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (x i - y j) ^ α

theorem rpowSubMatrix_def {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) :
    rpowSubMatrix α x y = Matrix.of fun i j ↦ (x i - y j) ^ α := rfl

@[simp, grind =]
theorem rpowSubMatrix_apply {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) (i j : Fin k) :
    rpowSubMatrix α x y i j = (x i - y j) ^ α := rfl

/-- Submatrix compatibility for `Matrix.rpowSubMatrix`. -/
theorem rpowSubMatrix_submatrix {k m : ℕ} (α : ℝ) (x y : Fin k → ℝ)
    (rows cols : Fin m → Fin k) :
    (rpowSubMatrix α x y).submatrix rows cols = rpowSubMatrix α (x ∘ rows) (y ∘ cols) := rfl

/-- The `k × k` Karlin kernel matrix `((Real.karlinOmega (x i - y j)) ^ α)`. -/
noncomputable def karlinOmegaMatrix {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ (Real.karlinOmega (x i - y j)) ^ α

theorem karlinOmegaMatrix_def {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) :
    karlinOmegaMatrix α x y = Matrix.of fun i j ↦ (Real.karlinOmega (x i - y j)) ^ α := rfl

@[simp, grind =]
theorem karlinOmegaMatrix_apply {k : ℕ} (α : ℝ) (x y : Fin k → ℝ) (i j : Fin k) :
    karlinOmegaMatrix α x y i j = (Real.karlinOmega (x i - y j)) ^ α := rfl

/-- Submatrix compatibility for `Matrix.karlinOmegaMatrix`. -/
theorem karlinOmegaMatrix_submatrix {k m : ℕ} (α : ℝ) (x y : Fin k → ℝ)
    (rows cols : Fin m → Fin k) :
    (karlinOmegaMatrix α x y).submatrix rows cols =
      karlinOmegaMatrix α (x ∘ rows) (y ∘ cols) := rfl

/-- When `y j < x i` for all `i, j`, `karlinOmegaMatrix α x y` is two-sided positive diagonally
equivalent to `rpowSubMatrix α x y`. -/
theorem karlinOmegaMatrix_eq_diagonal_mul_rpowSubMatrix_mul_diagonal {k : ℕ} (α : ℝ)
    {x y : Fin k → ℝ} (hsep : ∀ i j, y j < x i) :
    karlinOmegaMatrix α x y =
      diagonal (fun i ↦ Real.exp (-α * x i)) * rpowSubMatrix α x y *
        diagonal (fun j ↦ Real.exp (α * y j)) := by
  ext i j
  simp only [karlinOmegaMatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    rpowSubMatrix_apply]
  have hxy : 0 < x i - y j := sub_pos.mpr (hsep i j)
  rw [Real.karlinOmega_of_pos hxy, Real.mul_rpow hxy.le (Real.exp_pos _).le,
    ← Real.exp_mul, show -(x i - y j) * α = -α * x i + α * y j by ring, Real.exp_add]
  ring

private lemma det_karlinOmegaMatrix_eq {k : ℕ} (α : ℝ) {x y : Fin k → ℝ}
    (hsep : ∀ i j, y j < x i) :
    (karlinOmegaMatrix α x y).det =
      (∏ i, Real.exp (-α * x i)) * (rpowSubMatrix α x y).det *
        (∏ j, Real.exp (α * y j)) := by
  rw [karlinOmegaMatrix_eq_diagonal_mul_rpowSubMatrix_mul_diagonal α hsep,
    det_mul, det_mul, det_diagonal, det_diagonal]

private lemma det_karlinOmegaMatrix_pos_of_pos {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hsep : ∀ i j, y j < x i) (hdet : 0 < (rpowSubMatrix α x y).det) :
    0 < (karlinOmegaMatrix α x y).det := by
  rw [det_karlinOmegaMatrix_eq α hsep]
  exact mul_pos (mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _) hdet)
    (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

private lemma det_karlinOmegaMatrix_neg_of_neg {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hsep : ∀ i j, y j < x i) (hdet : (rpowSubMatrix α x y).det < 0) :
    (karlinOmegaMatrix α x y).det < 0 := by
  rw [det_karlinOmegaMatrix_eq α hsep]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    hdet) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)

end KernelDefs

/-! ### 3. Iterated 1D interval-integral determinant helpers -/

section IntegralHelpers

private lemma det_updateRow_eq_sum_erase {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (i₀ : Fin k) (v : Fin k → ℝ) :
    (M.updateRow i₀ v).det =
      ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℝ) *
          ∏ i ∈ Finset.univ.erase (σ.symm i₀), M (σ i) i) * v (σ.symm i₀) := by
  rw [det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm i₀)),
    Equiv.apply_symm_apply, updateRow_self]
  have hprod :
      ∏ i ∈ Finset.univ.erase (σ.symm i₀), M.updateRow i₀ v (σ i) i =
        ∏ i ∈ Finset.univ.erase (σ.symm i₀), M (σ i) i :=
    Finset.prod_congr rfl fun i hi ↦ by
      have hne : σ i ≠ i₀ := fun h ↦
        (Finset.mem_erase.mp hi).1 (σ.injective (h.trans (σ.apply_symm_apply i₀).symm))
      simp [updateRow_ne hne]
  rw [hprod]; ring

private lemma det_updateRow_intervalIntegral {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (i₀ : Fin k) (a b : ℝ) (f : ℝ → Fin k → ℝ)
    (hf : ∀ j, IntervalIntegrable (fun t ↦ f t j) MeasureTheory.volume a b) :
    (M.updateRow i₀ (fun j ↦ ∫ t in a..b, f t j)).det =
      ∫ t in a..b, (M.updateRow i₀ (f t)).det := by
  rw [det_updateRow_eq_sum_erase]
  have hint : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      IntervalIntegrable (fun t ↦ ((Equiv.Perm.sign σ : ℝ) *
        ∏ i ∈ Finset.univ.erase (σ.symm i₀), M (σ i) i) * f t (σ.symm i₀))
        MeasureTheory.volume a b :=
    fun σ _ ↦ (hf (σ.symm i₀)).const_mul _
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hint]
  exact intervalIntegral.integral_congr fun t _ ↦ (det_updateRow_eq_sum_erase M i₀ (f t)).symm

private noncomputable def iterIntervalIntegral :
    ∀ {r : ℕ}, (Fin r → ℝ) → (Fin r → ℝ) → ((Fin r → ℝ) → ℝ) → ℝ
  | 0, _, _, F => F 0
  | r + 1, a, b, F =>
    ∫ t in a (Fin.last r)..b (Fin.last r),
      iterIntervalIntegral (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun s ↦ F (Fin.snoc s t))

private lemma iterIntervalIntegral_const_mul {r : ℕ} (a b : Fin r → ℝ) (c : ℝ)
    (F : (Fin r → ℝ) → ℝ) :
    iterIntervalIntegral a b (fun t ↦ c * F t) = c * iterIntervalIntegral a b F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterIntervalIntegral, ih, intervalIntegral.integral_const_mul]

private lemma continuous_iterIntervalIntegral {X : Type*} [TopologicalSpace X] {r : ℕ}
    (a b : Fin r → ℝ) (H : X → (Fin r → ℝ) → ℝ)
    (hH : Continuous fun p : X × (Fin r → ℝ) ↦ H p.1 p.2) :
    Continuous fun x ↦ iterIntervalIntegral a b (H x) := by
  induction r generalizing X with
  | zero =>
    change Continuous fun x ↦ (fun p : X × (Fin 0 → ℝ) ↦ H p.1 p.2) (x, 0)
    exact hH.comp (continuous_id.prodMk continuous_const)
  | succ r ih =>
    simp only [iterIntervalIntegral]
    have hsnoc :
        Continuous fun p : (X × ℝ) × (Fin r → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1.2 := by
      refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_fst.snd
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
    have hinner : Continuous fun p : X × ℝ ↦
        iterIntervalIntegral (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
          (fun s ↦ H p.1 (Fin.snoc s p.2)) :=
      ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun (p : X × ℝ) s ↦ H p.1 (Fin.snoc s p.2))
        (hH.comp ((continuous_fst.comp continuous_fst).prodMk hsnoc))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hinner _ _

private lemma iterIntervalIntegral_congr_box {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ i, a i ≤ b i) {F G : (Fin r → ℝ) → ℝ}
    (hFG : ∀ t : Fin r → ℝ, (∀ i, t i ∈ Set.Icc (a i) (b i)) → F t = G t) :
    iterIntervalIntegral a b F = iterIntervalIntegral a b G := by
  induction r with
  | zero => exact hFG 0 fun i ↦ i.elim0
  | succ r ih =>
    simp only [iterIntervalIntegral]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (hab (Fin.last r))] at ht
    refine ih (fun i ↦ hab i.castSucc) fun s hs ↦ hFG (Fin.snoc s t) fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using ht
    · simpa [Fin.snoc_castSucc] using hs j

private def clampBox {r : ℕ} (a b : Fin r → ℝ) (t : Fin r → ℝ) : Fin r → ℝ :=
  fun i ↦ max (a i) (min (b i) (t i))

private lemma continuous_clampBox {r : ℕ} (a b : Fin r → ℝ) : Continuous (clampBox a b) :=
  continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i))

private lemma clampBox_mem_box {r : ℕ} {a b : Fin r → ℝ} (hab : ∀ i, a i ≤ b i)
    (t : Fin r → ℝ) :
    clampBox a b t ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := fun i _ ↦ by
  simp only [clampBox, Set.mem_Icc, le_max_iff, max_le_iff, min_le_iff]
  exact ⟨Or.inl le_rfl, hab i, Or.inl le_rfl⟩

private lemma clampBox_eq_self {r : ℕ} {a b t : Fin r → ℝ}
    (ht : t ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) :
    clampBox a b t = t := by
  ext i
  have hi := ht i (Set.mem_univ i)
  simp only [clampBox, Set.mem_Icc] at hi ⊢
  rw [min_eq_right hi.2, max_eq_right hi.1]

private lemma iterIntervalIntegral_pos_of_continuousOn {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ i, a i < b i) {F : (Fin r → ℝ) → ℝ}
    (hF : ContinuousOn F (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)))
    (hpos : ∀ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ioo (a i) (b i)) → 0 < F t) :
    0 < iterIntervalIntegral a b F := by
  induction r with
  | zero => exact hpos 0 fun i ↦ i.elim0
  | succ r ih =>
    let G : (Fin (r + 1) → ℝ) → ℝ := F ∘ clampBox a b
    have hG_cont : Continuous G :=
      hF.comp_continuous (continuous_clampBox a b) (clampBox_mem_box fun i ↦ (hab i).le)
    rw [iterIntervalIntegral_congr_box (G := G) (fun i ↦ (hab i).le) fun t ht ↦ by
      dsimp only [G, Function.comp_apply]; rw [clampBox_eq_self fun i _ ↦ ht i]]
    let φ : ℝ → ℝ := fun t ↦
      iterIntervalIntegral (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (fun s ↦ G (Fin.snoc s t))
    change 0 < ∫ t in a (Fin.last r)..b (Fin.last r), φ t
    have hφ_cont : Continuous φ := by
      refine continuous_iterIntervalIntegral (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
        (fun t s ↦ G (Fin.snoc s t)) (hG_cont.comp ?_)
      refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_fst
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
    have hφ_pos : ∀ t ∈ Set.Ioo (a (Fin.last r)) (b (Fin.last r)), 0 < φ t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (a (Fin.last r)) (b (Fin.last r)) := Set.Ioo_subset_Icc_self ht
      have hsnoc_mem : ∀ s ∈ Set.pi Set.univ (fun i : Fin r ↦ Set.Icc (a i.castSucc)
          (b i.castSucc)),
          Fin.snoc (α := fun _ ↦ ℝ) s t ∈ Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) := by
        intro s hs i _
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using ht_icc
        · simpa [Fin.snoc_castSucc] using hs j (Set.mem_univ j)
      have hcongr : φ t = iterIntervalIntegral (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
          (fun s ↦ F (Fin.snoc s t)) :=
        iterIntervalIntegral_congr_box (fun i ↦ (hab i.castSucc).le) fun s hs ↦ by
          dsimp only [G, Function.comp_apply]
          rw [clampBox_eq_self (hsnoc_mem s (fun i _ ↦ hs i))]
      rw [hcongr]
      refine ih (fun i ↦ hab i.castSucc) (hF.comp ?_ hsnoc_mem) fun s hs ↦ hpos _ fun i ↦ ?_
      · refine (continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i).continuousOn
        · simp only [Fin.snoc_last]; exact continuous_const
        · simp only [Fin.snoc_castSucc]; exact continuous_apply j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using ht
        · simpa [Fin.snoc_castSucc] using hs j
    have hφ_nonneg : ∀ t ∈ Set.Icc (a (Fin.last r)) (b (Fin.last r)), 0 ≤ φ t := by
      intro t ht
      have hcl : Set.Icc (a (Fin.last r)) (b (Fin.last r)) =
          closure (Set.Ioo (a (Fin.last r)) (b (Fin.last r))) :=
        (closure_Ioo (hab (Fin.last r)).ne).symm
      have hsub : Set.Ioo (a (Fin.last r)) (b (Fin.last r)) ⊆ φ ⁻¹' Set.Ici 0 :=
        fun u hu ↦ (hφ_pos u hu).le
      exact (isClosed_Ici.preimage hφ_cont).closure_subset_iff.mpr hsub (hcl ▸ ht)
    have hmid : (a (Fin.last r) + b (Fin.last r)) / 2 ∈
        Set.Ioo (a (Fin.last r)) (b (Fin.last r)) :=
      ⟨by linarith [hab (Fin.last r)], by linarith [hab (Fin.last r)]⟩
    exact intervalIntegral.integral_pos (hab (Fin.last r)) hφ_cont.continuousOn
      (fun t ht ↦ hφ_nonneg t (Set.Ioc_subset_Icc_self ht))
      ⟨_, Set.Ioo_subset_Icc_self hmid, hφ_pos _ hmid⟩

private lemma det_integral_rows_eq_iterIntervalIntegral {m : ℕ} (a b : Fin m → ℝ)
    (f : Fin m → ℝ → Fin m → ℝ)
    (hf : ∀ i j, IntervalIntegrable (fun t ↦ f i t j) MeasureTheory.volume (a i) (b i)) :
    (Matrix.of fun i j ↦ ∫ t in a i..b i, f i t j).det =
      iterIntervalIntegral a b (fun t ↦ (Matrix.of fun i j ↦ f i (t i) j).det) := by
  let intRows (r : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if i.val < r then ∫ t in a i..b i, f i t j else B i j
  let patchRows (r : ℕ) (B : Matrix (Fin m) (Fin m) ℝ) (t : Fin r → ℝ) :
      Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ if h : i.val < r then f i (t ⟨i.val, h⟩) j else B i j
  have haux : ∀ (r : ℕ) (hr : r ≤ m) (B : Matrix (Fin m) (Fin m) ℝ),
      (intRows r B).det =
        iterIntervalIntegral (fun i : Fin r ↦ a ⟨i.val, by omega⟩)
          (fun i : Fin r ↦ b ⟨i.val, by omega⟩) (fun t ↦ (patchRows r B t).det) := by
    intro r
    induction r with
    | zero =>
      intro _ B
      have h1 : intRows 0 B = B := by ext i j; simp [intRows]
      have h2 : patchRows 0 B 0 = B := by ext i j; simp [patchRows]
      rw [h1, iterIntervalIntegral, h2]
    | succ r ih =>
      intro hr B
      let i₀ : Fin m := ⟨r, hr⟩
      have hupd : intRows (r + 1) B =
          (intRows r B).updateRow i₀ (fun j ↦ ∫ t in a i₀..b i₀, f i₀ t j) := by
        ext i j
        by_cases hi : i = i₀
        · subst hi; simp [intRows, i₀]
        · have hval : i.val ≠ r := fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
          rw [updateRow_ne hi]; dsimp only [intRows, Matrix.of_apply]
          split_ifs <;> first | rfl | exact absurd (by omega) hval
      rw [hupd, det_updateRow_intervalIntegral (intRows r B) i₀ (a i₀) (b i₀) (f i₀) (hf i₀)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hupd2 : (intRows r B).updateRow i₀ (f i₀ t) =
          intRows r (B.updateRow i₀ (f i₀ t)) := by
        ext i j
        by_cases hi : i = i₀
        · subst hi; simp [intRows, i₀]
        · rw [updateRow_ne hi]; dsimp only [intRows, Matrix.of_apply]; rw [updateRow_ne hi]
      rw [hupd2, ih (by omega) (B.updateRow i₀ (f i₀ t))]
      congr 1; ext s; congr 1; ext i col
      simp only [patchRows, Matrix.of_apply]
      by_cases hlt : i.val < r
      · have hlt' : i.val < r + 1 := by omega
        have hcast : (⟨i.val, hlt'⟩ : Fin (r + 1)) = (⟨i.val, hlt⟩ : Fin r).castSucc := rfl
        rw [dite_eq_left hlt, dite_eq_left hlt']
        simp only [hcast, Fin.snoc_castSucc]
      · by_cases hi : i = i₀
        · subst hi
          have hlast : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := rfl
          simp only [i₀, lt_self_iff_false, ↓reduceDIte, updateRow_self]
          rw [dite_eq_left (Nat.lt_succ_self r)]; simp only [hlast, Fin.snoc_last]
        · have hval : i.val ≠ r := fun h ↦ hi (Fin.ext (by simpa [i₀] using h))
          have hnlt' : ¬ i.val < r + 1 := by omega
          rw [dite_eq_right hlt, dite_eq_right hnlt', updateRow_ne hi]
  have hres := haux m le_rfl 0
  have hint : intRows m 0 = Matrix.of fun i j ↦ ∫ t in a i..b i, f i t j := by
    ext i j; simp [intRows, i.isLt]
  have hpatch (t : Fin m → ℝ) : patchRows m 0 t = Matrix.of fun i j ↦ f i (t i) j := by
    ext i j; simp [patchRows, i.isLt]
  rw [hint] at hres; simpa [hpatch] using hres

end IntegralHelpers

/-! ### 4. Khare's exact determinant sign theorem for power-difference and Karlin matrices -/

section DetSignTheorem

/-- For any natural number `r` with `r + 1 < k`, the `k × k` power-difference matrix
`rpowSubMatrix (r : ℝ) x y` has zero determinant. -/
theorem det_rpowSubMatrix_eq_zero_of_nat {k r : ℕ} {α : ℝ} (x y : Fin k → ℝ)
    (hr : r + 1 < k) (hα : α = (r : ℝ)) :
    (rpowSubMatrix α x y).det = 0 := by
  subst hα
  let B : Matrix (Fin k) (Fin (r + 1)) ℝ :=
    Matrix.of fun i m ↦ (r.choose m.val : ℝ) * (x i) ^ m.val
  let C : Matrix (Fin (r + 1)) (Fin k) ℝ :=
    Matrix.of fun m j ↦ (-y j) ^ (r - m.val)
  have hmul : rpowSubMatrix (r : ℝ) x y = B * C := by
    ext i j
    simp only [rpowSubMatrix_apply, Real.rpow_natCast, Matrix.mul_apply, B, C, Matrix.of_apply]
    rw [show x i - y j = x i + (-y j) by ring, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hmul, ← submatrix_id_id (B * C), det_submatrix_mul_eq_sum_powersetCard]
  have hempty : IsEmpty {s : Finset (Fin (r + 1)) // s.card = k} :=
    ⟨fun s ↦ by
      have hcard := s.val.card_le_univ
      rw [Fintype.card_fin, s.property] at hcard
      omega⟩
  simp

private lemma det_continuousOn_box {m : ℕ} {a b : Fin m → ℝ} {v : Fin m → ℝ}
    (hv_pos : ∀ i j, ∀ t ∈ Set.Icc (a i) (b i), 0 < 1 - v j * t) (p : ℝ) :
    ContinuousOn (fun t : Fin m → ℝ ↦ (Matrix.of fun i j ↦ (1 - v j * t i) ^ p).det)
      (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := by
  simp_rw [det_apply']
  refine continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul ?_
  refine continuousOn_finsetProd _ fun i _ ↦ ?_
  simp only [Matrix.of_apply]
  have hlin : ContinuousOn (fun t : Fin m → ℝ ↦ 1 - v i * t (σ i))
      (Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) :=
    (continuous_const.sub (continuous_const.mul (continuous_apply (σ i)))).continuousOn
  exact hlin.rpow_const fun t ht ↦
    Or.inl (hv_pos (σ i) i (t (σ i)) (ht (σ i) (Set.mem_univ _))).ne'

private lemma rpow_one_sub_mul_eq_integral {a b v α : ℝ} (hab : a ≤ b)
    (hv : ∀ t ∈ Set.Icc a b, 0 < 1 - v * t) :
    (1 - v * a) ^ α - (1 - v * b) ^ α =
      α * v * ∫ t in a..b, (1 - v * t) ^ (α - 1) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ -(1 - v * s) ^ α) (α * v * (1 - v * t) ^ (α - 1)) t := by
    intro t ht
    rw [huIcc] at ht
    have hlin : HasDerivAt (fun s ↦ 1 - v * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul v).const_sub 1
    have hp : HasDerivAt (fun s ↦ -(1 - v * s) ^ α) (α * v * (1 - v * t) ^ (α - 1)) t := by
      convert (hlin.rpow_const (Or.inl (hv t ht).ne')).neg using 1; ring
    exact hp
  have hcont : ContinuousOn (fun t ↦ α * v * (1 - v * t) ^ (α - 1)) (Set.uIcc a b) := by
    rw [huIcc]
    exact continuousOn_const.mul ((continuous_const.sub (continuous_const.mul
      continuous_id)).continuousOn.rpow_const fun t ht ↦ Or.inl (hv t ht).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hint
  linarith

/-- Khare's exact determinant sign theorem (product form): if `x, y : Fin k → ℝ` are strictly
increasing with `y j < x i` for all `i, j`, and `α` avoids the nonnegative integers `r` with
`r + 1 < k`, then
`(∏ r ∈ Finset.range (k - 1), (α - r) ^ (k - 1 - r)) * det (rpowSubMatrix α x y) > 0`. -/
theorem prod_mul_det_rpowSubMatrix_pos {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hα : ∀ r : ℕ, r + 1 < k → α ≠ (r : ℝ)) :
    0 < (∏ r ∈ Finset.range (k - 1), (α - (r : ℝ)) ^ (k - 1 - r)) *
      (rpowSubMatrix α x y).det := by
  have hgen : ∀ (m : ℕ) (β : ℝ) {x' y' : Fin m → ℝ}, StrictMono x' → StrictMono y' →
      (∀ i j, y' j < x' i) → (∀ r : ℕ, r + 1 < m → β ≠ (r : ℝ)) →
      0 < (∏ r ∈ Finset.range (m - 1), (β - (r : ℝ)) ^ (m - 1 - r)) *
        (rpowSubMatrix β x' y').det := by
    intro m
    induction m with
    | zero => intro β x' y' _ _ _ _; simp [det_isEmpty]
    | succ k ih =>
      match k with
      | 0 =>
        intro β x' y' _ _ hsep' _
        simp only [Nat.add_sub_cancel, Finset.range_zero, Finset.prod_empty, one_mul]
        rw [det_fin_one (A := (rpowSubMatrix β x' y' : Matrix (Fin 1) (Fin 1) ℝ)),
          rpowSubMatrix_apply]
        exact Real.rpow_pos_of_pos (sub_pos.mpr (hsep' 0 0)) β
      | n + 1 =>
        intro β x' y' hx' hy' hsep' hβ
        have hβ0 : β ≠ 0 := by simpa using hβ 0 (by omega)
        have hβ' : ∀ r : ℕ, r + 1 < n + 1 → β - 1 ≠ (r : ℝ) := by
          intro r hr hEq
          exact hβ (r + 1) (by omega) (by push_cast; linarith)
        let u : Fin (n + 2) → ℝ := fun i ↦ (x' i - y' 0)⁻¹
        let v : Fin (n + 1) → ℝ := fun j ↦ y' j.succ - y' 0
        let a : Fin (n + 1) → ℝ := fun i ↦ u i.succ
        let b : Fin (n + 1) → ℝ := fun i ↦ u i.castSucc
        have hxy0 (i : Fin (n + 2)) : 0 < x' i - y' 0 := sub_pos.mpr (hsep' i 0)
        have hu_pos (i : Fin (n + 2)) : 0 < u i := inv_pos.mpr (hxy0 i)
        have hu_anti : StrictAnti u := fun i j hij ↦
          (inv_lt_inv₀ (hxy0 j) (hxy0 i)).mpr (sub_lt_sub_right (hx' hij) (y' 0))
        have hab : ∀ i : Fin (n + 1), a i < b i :=
          fun i ↦ hu_anti (Fin.castSucc_lt_succ (i := i))
        have hv_pos : ∀ j : Fin (n + 1), 0 < v j := fun j ↦ sub_pos.mpr (hy' (Fin.succ_pos j))
        have hv_mono : StrictMono v := fun i j hij ↦
          sub_lt_sub_right (hy' (Fin.succ_lt_succ_iff.mpr hij)) (y' 0)
        have h1vu_eq (i : Fin (n + 2)) (j : Fin (n + 1)) :
            1 - v j * u i = (x' i - y' j.succ) / (x' i - y' 0) := by
          dsimp only [u, v]
          have hne := (hxy0 i).ne'
          field_simp; ring
        have h1vu_pos (i : Fin (n + 2)) (j : Fin (n + 1)) : 0 < 1 - v j * u i := by
          rw [h1vu_eq]; exact div_pos (sub_pos.mpr (hsep' i j.succ)) (hxy0 i)
        have hv_box (i : Fin (n + 1)) (j : Fin (n + 1)) :
            ∀ t ∈ Set.Icc (a i) (b i), 0 < 1 - v j * t := by
          intro t ht
          have h1 : v j * t ≤ v j * b i := mul_le_mul_of_nonneg_left ht.2 (hv_pos j).le
          linarith [h1vu_pos i.castSucc j]
        let G : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
          Matrix.of fun i j ↦ Fin.cases 1 (fun j' ↦ (1 - v j' * u i) ^ β) j
        have hmat_fac : rpowSubMatrix β x' y' =
            diagonal (fun i ↦ (x' i - y' 0) ^ β) * G := by
          ext i j
          simp only [rpowSubMatrix_apply, Matrix.diagonal_mul, G, Matrix.of_apply]
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp
          · simp only [Fin.cases_succ]
            rw [← Real.mul_rpow (hxy0 i).le (h1vu_pos i j').le, h1vu_eq]
            congr 1
            have hne := (hxy0 i).ne'
            field_simp
        have hdetG : G.det = (Matrix.of fun i j : Fin (n + 1) ↦
            (1 - v j * a i) ^ β - (1 - v j * b i) ^ β).det :=
          det_eq_det_of_col_zero_eq_one G (fun i ↦ by simp [G])
        let I : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
          Matrix.of fun i j ↦ ∫ t in a i..b i, (1 - v j * t) ^ (β - 1)
        have hG_I : G.det = β ^ (n + 1) * I.det * ∏ j, v j := by
          have hdiff : (Matrix.of fun i j : Fin (n + 1) ↦
              (1 - v j * a i) ^ β - (1 - v j * b i) ^ β) =
              diagonal (fun _ ↦ β) * I * diagonal v := by
            ext i j
            simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, I]
            rw [rpow_one_sub_mul_eq_integral (hab i).le (hv_box i j)]
            ring
          rw [hdetG, hdiff, det_mul, det_mul, det_diagonal, det_diagonal,
            Finset.prod_const, Finset.card_fin]
        have hf_int (i j : Fin (n + 1)) :
            IntervalIntegrable (fun t ↦ (1 - v j * t) ^ (β - 1)) MeasureTheory.volume
              (a i) (b i) := by
          have hcont :
              ContinuousOn (fun t ↦ (1 - v j * t) ^ (β - 1)) (Set.uIcc (a i) (b i)) := by
            rw [Set.uIcc_of_le (hab i).le]
            exact (continuous_const.sub (continuous_const.mul
              continuous_id)).continuousOn.rpow_const fun t ht ↦ Or.inl (hv_box i j t ht).ne'
          exact hcont.intervalIntegrable
        have hI_iter : I.det = iterIntervalIntegral a b
            (fun t ↦ (Matrix.of fun i j : Fin (n + 1) ↦ (1 - v j * t i) ^ (β - 1)).det) :=
          det_integral_rows_eq_iterIntervalIntegral a b (fun _ t j ↦ (1 - v j * t) ^ (β - 1))
            hf_int
        let P := ∏ r ∈ Finset.range n, ((β - 1) - (r : ℝ)) ^ (n - r)
        have hP_mul : ∏ r ∈ Finset.range (n + 1), (β - (r : ℝ)) ^ (n + 1 - r) =
            β ^ (n + 1) * P := by
          rw [Finset.prod_range_succ']
          simp only [Nat.cast_zero, sub_zero, Nat.sub_zero, mul_comm _ (β ^ (n + 1))]
          congr 1
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          have hsub : β - ((r + 1 : ℕ) : ℝ) = (β - 1) - (r : ℝ) := by push_cast; ring
          rw [hsub, show n + 1 - (r + 1) = n - r by omega]
        have hPI_pos : 0 < P * I.det := by
          rw [hI_iter, ← iterIntervalIntegral_const_mul]
          refine iterIntervalIntegral_pos_of_continuousOn hab ?_ fun t ht ↦ ?_
          · exact continuousOn_const.mul (det_continuousOn_box hv_box (β - 1))
          · have ht_pos (i : Fin (n + 1)) : 0 < t i := (hu_pos i.succ).trans (ht i).1
            have ht_anti : StrictAnti t := fun i₁ i₂ hij ↦ by
              have hle : i₁.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hij
              exact (ht i₂).2.trans_le ((hu_anti.antitone hle).trans (ht i₁).1.le)
            have hinv_mono : StrictMono (fun i ↦ (t i)⁻¹) := fun i₁ i₂ hij ↦
              (inv_lt_inv₀ (ht_pos i₁) (ht_pos i₂)).mpr (ht_anti hij)
            have hsep_t (i j : Fin (n + 1)) : v j < (t i)⁻¹ := by
              have h1 : 0 < 1 - v j * t i :=
                hv_box i j (t i) (Set.Ioo_subset_Icc_self (ht i))
              rw [← one_div]
              exact (lt_div_iff₀ (ht_pos i)).mpr (by linarith)
            have hdet_t :
                (Matrix.of fun i j : Fin (n + 1) ↦ (1 - v j * t i) ^ (β - 1)).det =
                  (∏ i, (t i) ^ (β - 1)) *
                    (rpowSubMatrix (β - 1) (fun i ↦ (t i)⁻¹) v).det := by
              have hmat_t : (Matrix.of fun i j : Fin (n + 1) ↦ (1 - v j * t i) ^ (β - 1)) =
                  diagonal (fun i ↦ (t i) ^ (β - 1)) *
                    rpowSubMatrix (β - 1) (fun i ↦ (t i)⁻¹) v := by
                ext i j
                simp only [Matrix.of_apply, Matrix.diagonal_mul, rpowSubMatrix_apply]
                rw [← Real.mul_rpow (ht_pos i).le (sub_pos.mpr (hsep_t i j)).le]
                congr 1
                have hne := (ht_pos i).ne'
                field_simp
              rw [hmat_t, det_mul, det_diagonal]
            rw [hdet_t, show P * ((∏ i, t i ^ (β - 1)) *
                (rpowSubMatrix (β - 1) (fun i ↦ (t i)⁻¹) v).det) =
                (∏ i, t i ^ (β - 1)) *
                  (P * (rpowSubMatrix (β - 1) (fun i ↦ (t i)⁻¹) v).det) by ring]
            exact mul_pos (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (ht_pos i) _)
              (ih (β - 1) hinv_mono hv_mono hsep_t hβ')
        have hdet_fac : (rpowSubMatrix β x' y').det =
            (∏ i, (x' i - y' 0) ^ β) * (β ^ (n + 1) * I.det * ∏ j, v j) := by
          rw [hmat_fac, det_mul, det_diagonal, hG_I]
        rw [Nat.add_sub_cancel, hP_mul, hdet_fac]
        have heq : (β ^ (n + 1) * P) * ((∏ i, (x' i - y' 0) ^ β) *
            (β ^ (n + 1) * I.det * ∏ j, v j)) =
            (∏ i, (x' i - y' 0) ^ β) * (∏ j, v j) * (β ^ (n + 1)) ^ 2 * (P * I.det) := by ring
        rw [heq]
        refine mul_pos (mul_pos (mul_pos ?_ ?_) ?_) hPI_pos
        · exact Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hxy0 i) β
        · exact Finset.prod_pos fun j _ ↦ hv_pos j
        · exact sq_pos_of_ne_zero (pow_ne_zero (n + 1) hβ0)
  exact hgen k α hx hy hsep hα

/-- For `k ≤ 1` or `(k : ℝ) - 2 < α`, the `k × k` power-difference determinant is strictly
positive. -/
theorem det_rpowSubMatrix_pos_of_gt {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hα : k ≤ 1 ∨ (k : ℝ) - 2 < α) :
    0 < (rpowSubMatrix α x y).det := by
  rcases le_or_gt k 1 with hk1 | hk2
  · interval_cases k
    · simp [det_isEmpty]
    · rw [det_fin_one, rpowSubMatrix_apply]
      exact Real.rpow_pos_of_pos (sub_pos.mpr (hsep 0 0)) α
  · have hgt : (k : ℝ) - 2 < α := hα.resolve_left (by omega)
    have hne : ∀ r : ℕ, r + 1 < k → α ≠ (r : ℝ) := fun r hr ↦ by
      have hcast : (r : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ k)
      linarith
    have hprod_pos : 0 < ∏ r ∈ Finset.range (k - 1), (α - (r : ℝ)) ^ (k - 1 - r) := by
      refine Finset.prod_pos fun r hr ↦ pow_pos ?_ _
      rw [Finset.mem_range] at hr
      have hcast : (r : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 2 ≤ k)
      linarith
    exact pos_of_mul_pos_right (prod_mul_det_rpowSubMatrix_pos hx hy hsep hne) hprod_pos.le

/-- For `3 ≤ k` and `(k : ℝ) - 3 < α < (k : ℝ) - 2`, the `k × k` power-difference determinant is
strictly negative. -/
theorem det_rpowSubMatrix_neg_of_mem_Ioo {k : ℕ} (hk : 3 ≤ k) {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hlo : (k : ℝ) - 3 < α) (hhi : α < (k : ℝ) - 2) :
    (rpowSubMatrix α x y).det < 0 := by
  have hne : ∀ r : ℕ, r + 1 < k → α ≠ (r : ℝ) := fun r hr ↦ by
    rcases Nat.lt_or_eq_of_le (show r ≤ k - 2 by omega) with hlt | rfl
    · have hle : (r : ℝ) ≤ (k : ℝ) - 3 := by
        have : r + 3 ≤ k := by omega
        have hcast : (r : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast this
        linarith
      linarith
    · have hcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      linarith
  have hprod_neg : (∏ r ∈ Finset.range (k - 1), (α - (r : ℝ)) ^ (k - 1 - r)) < 0 := by
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.prod_range_succ]
    have hfront : 0 < ∏ r ∈ Finset.range (k - 2), (α - (r : ℝ)) ^ (k - 2 + 1 - r) := by
      refine Finset.prod_pos fun r hr ↦ pow_pos ?_ _
      rw [Finset.mem_range] at hr
      have : r + 3 ≤ k := by omega
      have hcast : (r : ℝ) + 3 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hback : (α - ((k - 2 : ℕ) : ℝ)) ^ (k - 2 + 1 - (k - 2)) < 0 := by
      rw [show k - 2 + 1 - (k - 2) = 1 by omega, pow_one,
        show ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 by rw [Nat.cast_sub (by omega)]; norm_num]
      linarith
    exact mul_neg_of_pos_of_neg hfront hback
  exact neg_of_mul_pos_right (prod_mul_det_rpowSubMatrix_pos hx hy hsep hne) hprod_neg.le

/-- For `k = 0`, `k = 1`, or `(k : ℝ) - 2 < α`, the `k × k` power-difference matrix
`rpowSubMatrix α x y` is totally positive. -/
theorem isTotallyPositive_rpowSubMatrix_of_gt {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hα : k = 0 ∨ k = 1 ∨ (k : ℝ) - 2 < α) :
    (rpowSubMatrix α x y).IsTotallyPositive := by
  rw [isTotallyPositive_def]
  intro m rows cols hrows hcols
  rw [rpowSubMatrix_submatrix]
  have hm : m ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  refine det_rpowSubMatrix_pos_of_gt (hx.comp hrows) (hy.comp hcols) (fun _ _ ↦ hsep _ _) ?_
  rcases le_or_gt m 1 with hm1 | hm2
  · exact Or.inl hm1
  · rcases hα with rfl | rfl | hgt
    · omega
    · omega
    · have hcast : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hm
      exact Or.inr (by linarith)

/-- For `k = 0`, `k = 1`, or `(k : ℝ) - 2 < α`, the `k × k` Karlin kernel matrix
`karlinOmegaMatrix α x y` is totally positive. -/
theorem isTotallyPositive_karlinOmegaMatrix_of_gt {k : ℕ} {α : ℝ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hα : k = 0 ∨ k = 1 ∨ (k : ℝ) - 2 < α) :
    (karlinOmegaMatrix α x y).IsTotallyPositive := by
  rw [karlinOmegaMatrix_eq_diagonal_mul_rpowSubMatrix_mul_diagonal α hsep,
    isTotallyPositive_diagonal_mul_mul_diagonal_iff _ (fun _ ↦ Real.exp_pos _)
      (fun _ ↦ Real.exp_pos _)]
  exact isTotallyPositive_rpowSubMatrix_of_gt hx hy hsep hα

/-- For `3 ≤ k` and non-integer `α` with `0 < α < (k : ℝ) - 2`, the `k × k` Karlin kernel matrix
`karlinOmegaMatrix α x y` is not totally nonnegative of order `k`. -/
theorem not_isTotallyNonnegOfOrder_karlinOmegaMatrix {k : ℕ} (hk : 3 ≤ k) {α : ℝ}
    {x y : Fin k → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hsep : ∀ i j, y j < x i)
    (hα0 : 0 < α) (hαk : α < (k : ℝ) - 2) (hαint : ∀ m : ℤ, α ≠ (m : ℝ)) :
    ¬ (karlinOmegaMatrix α x y).IsTotallyNonnegOfOrder k := by
  intro hTN
  let m : ℕ := Nat.floor α
  have hm_le : (m : ℝ) ≤ α := Nat.floor_le hα0.le
  have hm_ne : α ≠ (m : ℝ) := by simpa using hαint (m : ℤ)
  have hm_lt : (m : ℝ) < α := lt_of_le_of_ne hm_le hm_ne.symm
  have hlt_succ : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  have hm_lt_k2 : m < k - 2 := by
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    exact Nat.cast_lt.mp (hm_lt.trans (hαk.trans_eq hk2_cast.symm))
  let s : ℕ := m + 3
  have hs_le : s ≤ k := by omega
  have h3s : 3 ≤ s := by omega
  let ι : Fin s → Fin k := Fin.castLE hs_le
  have hι : StrictMono ι := fun _ _ hab ↦ hab
  have hnonneg : 0 ≤ ((karlinOmegaMatrix α x y).submatrix ι ι).det := hTN hs_le hι hι
  rw [karlinOmegaMatrix_submatrix] at hnonneg
  have hlo : (s : ℝ) - 3 < α := by
    have : (s : ℝ) = (m : ℝ) + 3 := by push_cast [s]; rfl
    linarith
  have hhi : α < (s : ℝ) - 2 := by
    have : (s : ℝ) = (m : ℝ) + 3 := by push_cast [s]; rfl
    linarith
  have hneg : (karlinOmegaMatrix α (x ∘ ι) (y ∘ ι)).det < 0 :=
    det_karlinOmegaMatrix_neg_of_neg (fun _ _ ↦ hsep _ _)
      (det_rpowSubMatrix_neg_of_mem_Ioo h3s (hx.comp hι) (hy.comp hι) (fun _ _ ↦ hsep _ _)
        hlo hhi)
  exact not_lt_of_ge hnonneg hneg

/-- For `3 ≤ n` and `(n : ℝ) - 3 < α < (n : ℝ) - 2`, the `n × n` Karlin kernel matrix
`karlinOmegaMatrix α x y` is totally positive of order `n - 1` and has strictly negative
determinant. -/
theorem karlinOmegaMatrix_isTotallyPositiveOfOrder_pred_and_det_neg {n : ℕ} (hn : 3 ≤ n)
    {α : ℝ} {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hsep : ∀ i j, y j < x i) (hlo : (n : ℝ) - 3 < α) (hhi : α < (n : ℝ) - 2) :
    (karlinOmegaMatrix α x y).IsTotallyPositiveOfOrder (n - 1) ∧
      (karlinOmegaMatrix α x y).det < 0 := by
  refine ⟨?_, ?_⟩
  · rw [isTotallyPositiveOfOrder_def]
    intro k hk rows cols hrows hcols
    rw [karlinOmegaMatrix_submatrix]
    refine det_karlinOmegaMatrix_pos_of_pos (fun _ _ ↦ hsep _ _) ?_
    refine det_rpowSubMatrix_pos_of_gt (hx.comp hrows) (hy.comp hcols) (fun _ _ ↦ hsep _ _) ?_
    rcases le_or_gt k 1 with hk1 | hk2
    · exact Or.inl hk1
    · refine Or.inr ?_
      have hk_cast : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have hcast : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      linarith
  · exact det_karlinOmegaMatrix_neg_of_neg hsep
      (det_rpowSubMatrix_neg_of_mem_Ioo hn hx hy hsep hlo hhi)

private lemma nat_shift_strictMono (n : ℕ) :
    StrictMono (fun i : Fin n ↦ (i.val : ℝ) + (n : ℝ)) := fun _ _ hij ↦ by
  linarith [show (_ : ℝ) < _ from Nat.cast_lt.mpr hij]

private lemma nat_cast_strictMono (n : ℕ) : StrictMono (fun j : Fin n ↦ (j.val : ℝ)) :=
  fun _ _ hij ↦ Nat.cast_lt.mpr hij

private lemma nat_cast_lt_nat_shift (n : ℕ) (i j : Fin n) :
    (j.val : ℝ) < (i.val : ℝ) + (n : ℝ) := by
  have hj : (j.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr j.isLt
  have hi : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  linarith

/-- For every `n ≥ 3`, there exists an `n × n` real matrix that is totally positive of order `n - 1`
with strictly negative determinant. -/
theorem exists_isTotallyPositiveOfOrder_pred_and_det_neg (n : ℕ) (hn : 3 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyPositiveOfOrder (n - 1) ∧ A.det < 0 :=
  ⟨karlinOmegaMatrix ((n : ℝ) - 5 / 2) (fun i ↦ (i.val : ℝ) + (n : ℝ)) (fun j ↦ (j.val : ℝ)),
    karlinOmegaMatrix_isTotallyPositiveOfOrder_pred_and_det_neg hn (nat_shift_strictMono n)
      (nat_cast_strictMono n) (nat_cast_lt_nat_shift n) (by linarith) (by linarith)⟩

/-- For every `n ≥ 2`, there exists an `n × n` real matrix that is totally positive of order `n - 1`
with strictly negative determinant. -/
theorem exists_isTotallyPositiveOfOrder_pred_and_det_neg_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyPositiveOfOrder (n - 1) ∧ A.det < 0 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 : ℝ) else 2
    refine ⟨A, ?_, ?_⟩
    · rw [isTotallyPositiveOfOrder_def]
      intro k hk rows cols _ _
      have hk1 : k ≤ 1 := by omega
      interval_cases k
      · simp [det_isEmpty]
      · rw [det_fin_one, submatrix_apply]
        dsimp only [A, Matrix.of_apply]
        split_ifs <;> norm_num
    · rw [det_fin_two]
      dsimp only [A, Matrix.of_apply]
      norm_num
  · exact exists_isTotallyPositiveOfOrder_pred_and_det_neg n hgt

end DetSignTheorem

/-! ### 5. Concrete `Fin 3` witnesses -/

section Witnesses

/-- Concrete `3 × 3` Karlin kernel witness at exponent `α = 1 / 2`: totally positive of order `2`
with strictly negative determinant. -/
theorem karlinOmegaMatrix_half_finThree_isTotallyPositiveOfOrder_two_and_det_neg :
    (karlinOmegaMatrix (1 / 2) (fun i : Fin 3 ↦ (i.val : ℝ) + 3)
        (fun j : Fin 3 ↦ (j.val : ℝ))).IsTotallyPositiveOfOrder 2 ∧
      (karlinOmegaMatrix (1 / 2) (fun i : Fin 3 ↦ (i.val : ℝ) + 3)
        (fun j : Fin 3 ↦ (j.val : ℝ))).det < 0 := by
  simpa using karlinOmegaMatrix_isTotallyPositiveOfOrder_pred_and_det_neg (n := 3) le_rfl
    (nat_shift_strictMono 3) (nat_cast_strictMono 3) (nat_cast_lt_nat_shift 3)
    (by norm_num) (by norm_num)

/-- Concrete `3 × 3` Karlin kernel witness at exponent `α = 3 / 2`: totally positive (hence totally
positive of order `3`). -/
theorem karlinOmegaMatrix_three_halves_finThree_isTotallyPositive :
    (karlinOmegaMatrix (3 / 2) (fun i : Fin 3 ↦ (i.val : ℝ) + 3)
        (fun j : Fin 3 ↦ (j.val : ℝ))).IsTotallyPositiveOfOrder 3 ∧
      (karlinOmegaMatrix (3 / 2) (fun i : Fin 3 ↦ (i.val : ℝ) + 3)
        (fun j : Fin 3 ↦ (j.val : ℝ))).IsTotallyPositive := by
  have hTP := isTotallyPositive_karlinOmegaMatrix_of_gt (k := 3) (α := 3 / 2)
    (nat_shift_strictMono 3) (nat_cast_strictMono 3) (nat_cast_lt_nat_shift 3)
    (Or.inr (Or.inr (by norm_num)))
  exact ⟨hTP.ofOrder 3, hTP⟩

end Witnesses

end Matrix
