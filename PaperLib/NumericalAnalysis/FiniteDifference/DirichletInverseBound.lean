module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Matrix.Normed

/-!
# Discrete Green's Matrix and Operator Norm Bounds for 1D Dirichlet Stencils

This module defines the discrete Green's matrix `G_n` of the one-dimensional finite-difference
Dirichlet Laplacian stencil `T_n` (`Matrix.poissonTridiag n`), proves the exact two-sided inverse
identities `T_n * G_n = 1` and `G_n * T_n = 1`, establishes strict entrywise positivity of
`(T_n)⁻¹` and entrywise nonnegativity of all powers `(T_n)⁻¹ ^ k`, derives the exact row-sum
formula `∑ j, (G_n)_{i,j} = (i + 1)(n - i) / 2`, and proves the sharp `ℓ^∞` operator norm bounds
`‖(T_n)⁻¹‖_∞ ≤ (n + 1)^2 / 8`, `‖(T_n)⁻¹ ^ k‖_∞ ≤ ((n + 1)^2 / 8)^k`, and
`‖((-1)^k • T_n^k)⁻¹‖_∞ ≤ ((n + 1)^2 / 8)^k`, accompanied by base-case and sharpness witnesses.

## Main declarations

* `Matrix.poissonTridiagGreen`, `Matrix.poissonTridiagGreen_def`,
  `Matrix.poissonTridiagGreen_apply`, `Matrix.isSymm_poissonTridiagGreen`,
  `Matrix.poissonTridiagGreen_pos`: discrete Green's matrix `G_n`, definitional and entry
  formulas, symmetry, and strict entrywise positivity.
* `Matrix.poissonTridiag_mul_green`, `Matrix.poissonTridiagGreen_mul_poissonTridiag`,
  `Matrix.inv_poissonTridiag_eq_green`, `Matrix.inv_poissonTridiag_pos`,
  `Matrix.inv_poissonTridiag_pow_nonneg`: exact two-sided inverse identities `T_n * G_n = 1` and
  `G_n * T_n = 1`, identification `(T_n)⁻¹ = G_n`, strict positivity of `(T_n)⁻¹`, and
  entrywise nonnegativity of `(T_n)⁻¹ ^ k`.
* `Matrix.sum_poissonTridiagGreen_row`, `Matrix.sum_poissonTridiagGreen_row_le`,
  `Matrix.linftyOpNorm_inv_poissonTridiag_le`, `Matrix.linftyOpNorm_inv_poissonTridiag_pow_le`,
  `Matrix.linftyOpNorm_inv_evenCenteredDirichlet_le`: exact row sums of `G_n`, the AM-GM row-sum
  bound `(n + 1)^2 / 8`, and `ℓ^∞` operator norm bounds for `(T_n)⁻¹`, `(T_n)⁻¹ ^ k`, and
  `((-1)^k • T_n^k)⁻¹`.
* `Matrix.poissonTridiagGreen_two`, `Matrix.linftyOpNorm_inv_poissonTridiag_one`: concrete `2 × 2`
  Green's matrix witness and `1 × 1` sharpness witness `‖(T_1)⁻¹‖_∞ = 1 / 2`.

## References

* David Levin, *Manifold Data Imputation*, arXiv:2604.12871 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Matrix

section DirichletGreen

/-- Discrete Green's matrix `G_n` of the `n × n` 1D finite-difference Dirichlet Laplacian stencil
`T_n = Matrix.poissonTridiag n`, with `(i, j)`-entry
`min (i + 1) (j + 1) * (n - max i j) / (n + 1)`. -/
noncomputable def poissonTridiagGreen (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ((min (i.val + 1) (j.val + 1) : ℝ) * ((n - max i.val j.val : ℕ) : ℝ)) / ((n : ℝ) + 1)

/-- Definitional unfolding of `Matrix.poissonTridiagGreen`. -/
theorem poissonTridiagGreen_def (n : ℕ) :
    poissonTridiagGreen n =
      Matrix.of fun i j ↦
        ((min (i.val + 1) (j.val + 1) : ℝ) * ((n - max i.val j.val : ℕ) : ℝ)) / ((n : ℝ) + 1) :=
  rfl

/-- Entry formula for `Matrix.poissonTridiagGreen`. -/
@[simp, grind =]
theorem poissonTridiagGreen_apply (n : ℕ) (i j : Fin n) :
    poissonTridiagGreen n i j =
      ((min (i.val + 1) (j.val + 1) : ℝ) * ((n - max i.val j.val : ℕ) : ℝ)) / ((n : ℝ) + 1) :=
  rfl

/-- `Matrix.poissonTridiagGreen n` is symmetric. -/
theorem isSymm_poissonTridiagGreen (n : ℕ) : (poissonTridiagGreen n).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [poissonTridiagGreen_apply, min_comm (j.val + 1 : ℝ), max_comm j.val i.val, mul_comm]

/-- Every entry of `Matrix.poissonTridiagGreen n` is strictly positive. -/
theorem poissonTridiagGreen_pos (n : ℕ) (i j : Fin n) : 0 < poissonTridiagGreen n i j := by
  rw [poissonTridiagGreen_apply]
  have hi : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
  have hj : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  have hmin : (0 : ℝ) < min ((i.val : ℝ) + 1) ((j.val : ℝ) + 1) := lt_min hi hj
  have hmax_lt : max i.val j.val < n := max_lt i.isLt j.isLt
  have hsub : (0 : ℝ) < ((n - max i.val j.val : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt hmax_lt
  exact div_pos (mul_pos hmin hsub) (by positivity)

private noncomputable def greenKernel (n k r : ℕ) : ℝ :=
  ((min (r : ℝ) ((k : ℝ) + 1)) * ((n + 1 - max r (k + 1) : ℕ) : ℝ)) / ((n : ℝ) + 1)

private lemma greenKernel_zero (n k : ℕ) : greenKernel n k 0 = 0 := by
  unfold greenKernel
  have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  simp [min_eq_left hk]

private lemma greenKernel_succ_n (n : ℕ) {k : ℕ} (hk : k < n) : greenKernel n k (n + 1) = 0 := by
  unfold greenKernel
  have hmax : max (n + 1) (k + 1) = n + 1 := Nat.max_eq_left (by omega)
  simp [hmax]

private lemma greenKernel_succ_eq (n : ℕ) (j k : Fin n) :
    poissonTridiagGreen n j k = greenKernel n k.val (j.val + 1) := by
  rw [poissonTridiagGreen_apply]
  unfold greenKernel
  have hmax : max (j.val + 1) (k.val + 1) = max j.val k.val + 1 := by omega
  have hsub : n + 1 - max (j.val + 1) (k.val + 1) = n - max j.val k.val := by omega
  push_cast
  rw [hsub]

private lemma greenKernel_stencil_recurrence {n m k : ℕ} (hm : m < n) (hk : k < n) :
    2 * greenKernel n k (m + 1) - greenKernel n k m - greenKernel n k (m + 2) =
      if m = k then 1 else 0 := by
  unfold greenKernel
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  by_cases hmk : m = k
  · subst hmk
    have hmin0 : min (m : ℝ) ((m : ℝ) + 1) = (m : ℝ) := min_eq_left (by linarith)
    have hmin1 : min ((m + 1 : ℕ) : ℝ) ((m : ℝ) + 1) = (m : ℝ) + 1 := by
      push_cast; exact min_self _
    have hmin2 : min ((m + 2 : ℕ) : ℝ) ((m : ℝ) + 1) = (m : ℝ) + 1 := by
      push_cast; exact min_eq_right (by linarith)
    have hmax0 : max m (m + 1) = m + 1 := Nat.max_eq_right (by omega)
    have hmax1 : max (m + 1) (m + 1) = m + 1 := Nat.max_self _
    have hmax2 : max (m + 2) (m + 1) = m + 2 := Nat.max_eq_left (by omega)
    have hsub0 : ((n + 1 - max m (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [hmax0, Nat.cast_sub (by omega)]; push_cast; ring
    have hsub1 : ((n + 1 - max (m + 1) (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [hmax1, Nat.cast_sub (by omega)]; push_cast; ring
    have hsub2 : ((n + 1 - max (m + 2) (m + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
      rw [hmax2, Nat.cast_sub (by omega)]; push_cast; ring
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hmin0, hmin1, hmin2, hsub0, hsub1, hsub2]
    field_simp
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmk h).elim)]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · have hmin0 : min (m : ℝ) ((k : ℝ) + 1) = (m : ℝ) :=
        min_eq_left (by exact_mod_cast (show m ≤ k + 1 by omega))
      have hmin1 : min ((m + 1 : ℕ) : ℝ) ((k : ℝ) + 1) = (m : ℝ) + 1 := by
        have hle : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
          exact_mod_cast (show m + 1 ≤ k + 1 by omega)
        rw [min_eq_left hle]; push_cast; ring
      have hmin2 : min ((m + 2 : ℕ) : ℝ) ((k : ℝ) + 1) = (m : ℝ) + 2 := by
        have hle : ((m + 2 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
          exact_mod_cast (show m + 2 ≤ k + 1 by omega)
        rw [min_eq_left hle]; push_cast; ring
      have hmax0 : max m (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      have hmax1 : max (m + 1) (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      have hmax2 : max (m + 2) (k + 1) = k + 1 := Nat.max_eq_right (by omega)
      rw [hmin0, hmin1, hmin2, hmax0, hmax1, hmax2]
      field_simp
      ring
    · have hmin0 : min (m : ℝ) ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        min_eq_right (by exact_mod_cast (show k + 1 ≤ m by omega))
      have hmin1 : min ((m + 1 : ℕ) : ℝ) ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        min_eq_right (by exact_mod_cast (show k + 1 ≤ m + 1 by omega))
      have hmin2 : min ((m + 2 : ℕ) : ℝ) ((k : ℝ) + 1) = (k : ℝ) + 1 :=
        min_eq_right (by exact_mod_cast (show k + 1 ≤ m + 2 by omega))
      have hmax0 : max m (k + 1) = m := Nat.max_eq_left (by omega)
      have hmax1 : max (m + 1) (k + 1) = m + 1 := Nat.max_eq_left (by omega)
      have hmax2 : max (m + 2) (k + 1) = m + 2 := Nat.max_eq_left (by omega)
      have hsub0 : ((n + 1 - max m (k + 1) : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
        rw [hmax0, Nat.cast_sub (by omega)]; push_cast; ring
      have hsub1 : ((n + 1 - max (m + 1) (k + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
        rw [hmax1, Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((n + 1 - max (m + 2) (k + 1) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - 1 := by
        rw [hmax2, Nat.cast_sub (by omega)]; push_cast; ring
      rw [hmin0, hmin1, hmin2, hsub0, hsub1, hsub2]
      field_simp
      ring

private lemma sum_poissonTridiag_row (n : ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hfn : f (n + 1) = 0) (i : Fin n) :
    (∑ j : Fin n, poissonTridiag n i j * f (j.val + 1)) =
      2 * f (i.val + 1) - f i.val - f (i.val + 2) := by
  have ha : (∑ j : Fin n, (if i.val = j.val then (2 : ℝ) else 0) * f (j.val + 1)) =
      2 * f (i.val + 1) := by
    have hpt : ∀ j : Fin n, (if i.val = j.val then (2 : ℝ) else 0) * f (j.val + 1) =
        if j = i then 2 * f (i.val + 1) else 0 := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h.symm)
        simp [hij, hne]
    simp_rw [hpt]; simp
  have hb1 : (∑ j : Fin n, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * f (j.val + 1)) =
      -f (i.val + 2) := by
    by_cases hi : i.val + 1 < n
    · let j1 : Fin n := ⟨i.val + 1, hi⟩
      have hpt : ∀ j : Fin n, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * f (j.val + 1) =
          if j = j1 then -f (i.val + 2) else 0 := fun j ↦ by
        by_cases hj : j = j1
        · subst hj; simp [j1, add_assoc]
        · have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hj, hne]
      simp_rw [hpt]; simp
    · have hf2 : f (i.val + 2) = 0 := by rw [show i.val + 2 = n + 1 by omega, hfn]
      have h0 : ∀ j : Fin n, (if i.val + 1 = j.val then (-1 : ℝ) else 0) * f (j.val + 1) = 0 :=
        fun j ↦ by simp [show i.val + 1 ≠ j.val by omega]
      simp_rw [h0]; simp [hf2]
  have hb2 : (∑ j : Fin n, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * f (j.val + 1)) =
      -f i.val := by
    by_cases hi0 : i.val = 0
    · have h0 : ∀ j : Fin n, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * f (j.val + 1) = 0 :=
        fun j ↦ by simp [show j.val + 1 ≠ i.val by omega]
      simp_rw [h0]; simp [hi0, hf0]
    · let j0 : Fin n := ⟨i.val - 1, by omega⟩
      have hpt : ∀ j : Fin n, (if j.val + 1 = i.val then (-1 : ℝ) else 0) * f (j.val + 1) =
          if j = j0 then -f i.val else 0 := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [show j0.val + 1 = i.val by dsimp [j0]; omega]
        · simp [hj, show j.val + 1 ≠ i.val by intro h; apply hj; ext; dsimp [j0]; omega]
      simp_rw [hpt]; simp
  have hpoint : ∀ j : Fin n,
      poissonTridiag n i j * f (j.val + 1) =
        (if i.val = j.val then (2 : ℝ) else 0) * f (j.val + 1) +
        (if i.val + 1 = j.val then (-1 : ℝ) else 0) * f (j.val + 1) +
        (if j.val + 1 = i.val then (-1 : ℝ) else 0) * f (j.val + 1) := fun j ↦ by
    simp only [poissonTridiag_apply]
    by_cases h1 : i.val = j.val
    · simp [h1]
    · by_cases h2 : i.val + 1 = j.val
      · simp [h1, h2, show j.val + 1 ≠ i.val by omega]
      · by_cases h3 : j.val + 1 = i.val
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [ha, hb1, hb2]
  ring

/-- Right-inverse identity `T_n * G_n = 1` for the 1D Dirichlet Laplacian stencil. -/
theorem poissonTridiag_mul_green (n : ℕ) : poissonTridiag n * poissonTridiagGreen n = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [greenKernel_succ_eq n _ k]
  rw [sum_poissonTridiag_row n (greenKernel n k.val) (greenKernel_zero n k.val)
    (greenKernel_succ_n n k.isLt) i, greenKernel_stencil_recurrence i.isLt k.isLt]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    simp [hik, hne]

/-- Left-inverse identity `G_n * T_n = 1` for the 1D Dirichlet Laplacian stencil. -/
theorem poissonTridiagGreen_mul_poissonTridiag (n : ℕ) :
    poissonTridiagGreen n * poissonTridiag n = 1 := by
  have h := congr_arg Matrix.transpose (poissonTridiag_mul_green n)
  simpa only [Matrix.transpose_mul, (isSymm_poissonTridiagGreen n).eq,
    (isSymm_poissonTridiag n).eq, Matrix.transpose_one] using h

/-- The matrix inverse `(T_n)⁻¹` of `Matrix.poissonTridiag n` equals
`Matrix.poissonTridiagGreen n`. -/
theorem inv_poissonTridiag_eq_green (n : ℕ) : (poissonTridiag n)⁻¹ = poissonTridiagGreen n :=
  Matrix.inv_eq_right_inv (poissonTridiag_mul_green n)

/-- Every entry of `(Matrix.poissonTridiag n)⁻¹` is strictly positive. -/
theorem inv_poissonTridiag_pos (n : ℕ) (i j : Fin n) : 0 < (poissonTridiag n)⁻¹ i j := by
  rw [inv_poissonTridiag_eq_green]
  exact poissonTridiagGreen_pos n i j

/-- Every entry of every matrix power `((Matrix.poissonTridiag n)⁻¹) ^ k` is nonnegative. -/
theorem inv_poissonTridiag_pow_nonneg (n k : ℕ) (i j : Fin n) :
    0 ≤ ((poissonTridiag n)⁻¹ ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ih i r) (inv_poissonTridiag_pos n r j).le

private lemma two_mul_sum_range_succ (m : ℕ) :
    2 * (∑ r ∈ Finset.range m, (r + 1)) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma two_mul_sum_Ico_sub (a n : ℕ) (han : a ≤ n) :
    2 * (∑ r ∈ Finset.Ico a n, (n - r)) = (n - a) * (n - a + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ k ∈ Finset.range (n - a), n - (a + k) = (n - a - 1 - k) + 1 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_reflect (fun s ↦ s + 1) (n - a)]
  exact two_mul_sum_range_succ (n - a)

/-- Exact row sum of the discrete Green's matrix:
`∑ j : Fin n, G_n i j = (i + 1) * (n - i) / 2`. -/
theorem sum_poissonTridiagGreen_row (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, poissonTridiagGreen n i j = ((i.val + 1 : ℝ) * ((n - i.val : ℕ) : ℝ)) / 2 := by
  simp_rw [poissonTridiagGreen_apply]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    ((min (i.val + 1) (r + 1) : ℝ) * ((n - max i.val r : ℕ) : ℝ)) / ((n : ℝ) + 1))]
  rw [← Finset.sum_range_add_sum_Ico _ (show i.val + 1 ≤ n by omega)]
  have hleft_pt : ∀ r ∈ Finset.range (i.val + 1),
      ((min (i.val + 1) (r + 1) : ℝ) * ((n - max i.val r : ℕ) : ℝ)) / ((n : ℝ) + 1) =
        (((n - i.val : ℕ) : ℝ) / ((n : ℝ) + 1)) * ((r + 1 : ℕ) : ℝ) := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    have hmin : min ((i.val : ℝ) + 1) ((r : ℝ) + 1) = (r : ℝ) + 1 :=
      min_eq_right (by exact_mod_cast (show r + 1 ≤ i.val + 1 by omega))
    have hmax : max i.val r = i.val := Nat.max_eq_left (by omega)
    rw [hmin, hmax]
    push_cast
    ring
  have hright_pt : ∀ r ∈ Finset.Ico (i.val + 1) n,
      ((min (i.val + 1) (r + 1) : ℝ) * ((n - max i.val r : ℕ) : ℝ)) / ((n : ℝ) + 1) =
        (((i.val : ℝ) + 1) / ((n : ℝ) + 1)) * ((n - r : ℕ) : ℝ) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    have hmin : min ((i.val : ℝ) + 1) ((r : ℝ) + 1) = (i.val : ℝ) + 1 :=
      min_eq_left (by exact_mod_cast (show i.val + 1 ≤ r + 1 by omega))
    have hmax : max i.val r = r := Nat.max_eq_right (by omega)
    rw [hmin, hmax]
    ring
  rw [Finset.sum_congr rfl hleft_pt, Finset.sum_congr rfl hright_pt,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hsumL_nat := two_mul_sum_range_succ (i.val + 1)
  have hsumR_nat := two_mul_sum_Ico_sub (i.val + 1) n (by omega)
  have hsumL : (∑ r ∈ Finset.range (i.val + 1), ((r + 1 : ℕ) : ℝ)) =
      ((i.val : ℝ) + 1) * ((i.val : ℝ) + 2) / 2 := by
    have hcast : 2 * (∑ r ∈ Finset.range (i.val + 1), ((r + 1 : ℕ) : ℝ)) =
        ((i.val : ℝ) + 1) * ((i.val : ℝ) + 2) := by
      norm_cast
    linarith
  have hsumR : (∑ r ∈ Finset.Ico (i.val + 1) n, ((n - r : ℕ) : ℝ)) =
      ((n - i.val - 1 : ℕ) : ℝ) * ((n - i.val : ℕ) : ℝ) / 2 := by
    have hcast : 2 * (∑ r ∈ Finset.Ico (i.val + 1) n, ((n - r : ℕ) : ℝ)) =
        ((n - i.val - 1 : ℕ) : ℝ) * ((n - i.val : ℕ) : ℝ) := by
      norm_cast
      rw [hsumR_nat]
      congr 1; omega
    linarith
  rw [hsumL, hsumR]
  have hsum_mid : ((i.val : ℝ) + 2) + ((n - i.val - 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    ring
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  calc (((n - i.val : ℕ) : ℝ) / ((n : ℝ) + 1)) * (((i.val : ℝ) + 1) * ((i.val : ℝ) + 2) / 2) +
        (((i.val : ℝ) + 1) / ((n : ℝ) + 1)) *
          (((n - i.val - 1 : ℕ) : ℝ) * ((n - i.val : ℕ) : ℝ) / 2)
      = (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ) *
          (((i.val : ℝ) + 2) + ((n - i.val - 1 : ℕ) : ℝ))) / (2 * ((n : ℝ) + 1)) := by
        field_simp
    _ = (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ) * ((n : ℝ) + 1)) / (2 * ((n : ℝ) + 1)) := by
        rw [hsum_mid]
    _ = ((i.val + 1 : ℝ) * ((n - i.val : ℕ) : ℝ)) / 2 := by
        field_simp

/-- Sharp uniform row-sum bound `∑ j : Fin n, G_n i j ≤ (n + 1)^2 / 8` by AM-GM. -/
theorem sum_poissonTridiagGreen_row_le (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, poissonTridiagGreen n i j ≤ ((n : ℝ) + 1) ^ 2 / 8 := by
  rw [sum_poissonTridiagGreen_row n i]
  have hab : ((i.val : ℝ) + 1) + ((n - i.val : ℕ) : ℝ) = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega)]
    ring
  have hsq : 0 ≤ (((i.val : ℝ) + 1) - ((n - i.val : ℕ) : ℝ)) ^ 2 := sq_nonneg _
  nlinarith

/-- Sharp `ℓ^∞` operator norm bound `‖(T_n)⁻¹‖_∞ ≤ (n + 1)^2 / 8`. -/
theorem linftyOpNorm_inv_poissonTridiag_le (n : ℕ) :
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm
      (poissonTridiag n)⁻¹ ≤ ((n : ℝ) + 1) ^ 2 / 8 := by
  open scoped Matrix.Norms.Operator in
  rw [inv_poissonTridiag_eq_green, Matrix.linfty_opNorm_def]
  let B : NNReal := ⟨((n : ℝ) + 1) ^ 2 / 8, by positivity⟩
  change
    ((Finset.univ.sup fun i : Fin n ↦ ∑ j : Fin n, ‖poissonTridiagGreen n i j‖₊ : NNReal) : ℝ) ≤
      (B : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  have hnorm : ∀ j : Fin n, (‖poissonTridiagGreen n i j‖₊ : ℝ) = poissonTridiagGreen n i j :=
    fun j ↦ Real.norm_of_nonneg (poissonTridiagGreen_pos n i j).le
  simp_rw [hnorm]
  exact sum_poissonTridiagGreen_row_le n i

/-- `ℓ^∞` operator norm bound for powers of the inverse 1D Dirichlet stencil:
`‖(T_n)⁻¹ ^ k‖_∞ ≤ ((n + 1)^2 / 8)^k`. -/
theorem linftyOpNorm_inv_poissonTridiag_pow_le (n k : ℕ) :
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm
      ((poissonTridiag n)⁻¹ ^ k) ≤ (((n : ℝ) + 1) ^ 2 / 8) ^ k := by
  open scoped Matrix.Norms.Operator in
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.linfty_opNorm_def]
    calc ((Finset.univ.sup fun i : Fin n ↦
            ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊ : NNReal) : ℝ)
        ≤ ((1 : NNReal) : ℝ) := by
          rw [NNReal.coe_le_coe]
          refine Finset.sup_le fun i _ ↦ ?_
          have hsum : (∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊) = 1 := by
            have hpt : ∀ j : Fin n,
                ‖(1 : Matrix (Fin n) (Fin n) ℝ) i j‖₊ = if j = i then 1 else 0 := fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp
              · have hij : i ≠ j := Ne.symm hji
                simp [hij, hji]
            simp_rw [hpt]
            simp
          exact hsum.le
      _ = 1 := rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hmul := Matrix.linfty_opNorm_mul ((poissonTridiag n)⁻¹ ^ k) (poissonTridiag n)⁻¹
    have hbase := linftyOpNorm_inv_poissonTridiag_le n
    exact hmul.trans (mul_le_mul ih hbase (norm_nonneg _) (by positivity))

private lemma evenCenteredDirichlet_inv_eq (n k : ℕ) :
    (((-1 : ℝ) ^ k) • (poissonTridiag n ^ k))⁻¹ = ((-1 : ℝ) ^ k) • ((poissonTridiag n)⁻¹ ^ k) := by
  refine Matrix.inv_eq_right_inv ?_
  have hpow : poissonTridiag n ^ k * (poissonTridiag n)⁻¹ ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc poissonTridiag n ^ (k + 1) * (poissonTridiag n)⁻¹ ^ (k + 1)
          = (poissonTridiag n ^ k * poissonTridiag n) *
              ((poissonTridiag n)⁻¹ * (poissonTridiag n)⁻¹ ^ k) := by
              rw [pow_succ, pow_succ']
        _ = poissonTridiag n ^ k * (poissonTridiag n * (poissonTridiag n)⁻¹) *
              (poissonTridiag n)⁻¹ ^ k := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              rw [inv_poissonTridiag_eq_green, poissonTridiag_mul_green, Matrix.mul_one,
                ← inv_poissonTridiag_eq_green, ih]
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [smul_mul_smul_comm, hsign, hpow, one_smul]

/-- `ℓ^∞` operator norm bound for the inverse of the signed power `(-1)^k • T_n^k` representing
the centered `2k`-th order Dirichlet difference operator:
`‖((-1)^k • T_n^k)⁻¹‖_∞ ≤ ((n + 1)^2 / 8)^k`. -/
theorem linftyOpNorm_inv_evenCenteredDirichlet_le (n k : ℕ) :
    @Norm.norm (Matrix (Fin n) (Fin n) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm
      ((((-1 : ℝ) ^ k) • (poissonTridiag n ^ k))⁻¹) ≤ (((n : ℝ) + 1) ^ 2 / 8) ^ k := by
  open scoped Matrix.Norms.Operator in
  rw [evenCenteredDirichlet_inv_eq, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  exact linftyOpNorm_inv_poissonTridiag_pow_le n k

/-- Concrete `2 × 2` discrete Green's matrix witness:
`G_2 = [[2/3, 1/3], [1/3, 2/3]]`. -/
theorem poissonTridiagGreen_two :
    poissonTridiagGreen 2 =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (2 / 3 : ℝ) else (1 / 3 : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [poissonTridiagGreen_apply] <;> norm_num

/-- Base-case sharpness witness at `n = 1`: `‖(T_1)⁻¹‖_∞ = 1 / 2 = (1 + 1)^2 / 8`. -/
theorem linftyOpNorm_inv_poissonTridiag_one :
    @Norm.norm (Matrix (Fin 1) (Fin 1) ℝ) Matrix.linftyOpNormedAddCommGroup.toNorm
      (poissonTridiag 1)⁻¹ = 1 / 2 := by
  open scoped Matrix.Norms.Operator in
  rw [inv_poissonTridiag_eq_green, Matrix.linfty_opNorm_def]
  have hval : poissonTridiagGreen 1 0 0 = 1 / 2 := by
    simp [poissonTridiagGreen_apply]
    norm_num
  have hsup : ((Finset.univ.sup fun i : Fin 1 ↦
      ∑ j : Fin 1, ‖poissonTridiagGreen 1 i j‖₊ : NNReal) : ℝ) = 1 / 2 := by
    rw [Finset.univ_unique, Finset.sup_singleton, Finset.sum_singleton,
      coe_nnNorm, Fin.default_eq_zero, hval, Real.norm_of_nonneg (by norm_num)]
  exact hsup

end DirichletGreen

end Matrix
