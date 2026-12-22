module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Geometry.Euclidean.Volume.Measure

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Parallelotope Volume, Minimal Height, and Exterior-Power Decomposition

Parallelotope volume `InnerProductSpace.parallelepipedVol` and minimal height
`InnerProductSpace.minHeight` of finite vector configurations in real inner product spaces,
together with their fundamental algebraic, metric, measure-theoretic, and geometric properties
following E. Hakavuori and E. Le Donne, *Blowups and blowdowns of geodesics in Carnot groups*,
J. Differential Geom. 123 (2023), 267–310.

## Main declarations

- Parallelotope volume (`InnerProductSpace`):
  `parallelepipedVol`, `parallelepipedVol_def`, `parallelepipedVol_nonneg`, `parallelepipedVol_sq`,
  `continuous_parallelepipedVol`, `parallelepipedVol_fin_zero`, `parallelepipedVol_zero`,
  `parallelepipedVol_fin_one`, `parallelepipedVol_perm`,
  `parallelepipedVol_pos_iff_linearIndependent`,
  `parallelepipedVol_eq_zero_of_not_linearIndependent`, `parallelepipedVol_eq_norm_ιMulti`,
  `parallelepipedVol_eq_euclideanHausdorffMeasure`, `parallelepipedVol_eq_infDist_mul`,
  `parallelepipedVol_eq_one_of_orthonormal`.
- Minimal height (`InnerProductSpace`):
  `minHeight`, `minHeight_def`, `minHeight_fin_zero`, `minHeight_zero`, `minHeight_succ`,
  `minHeight_nonneg`, `minHeight_fin_one`, `minHeight_le_infDist`, `le_minHeight_iff`,
  `minHeight_perm`, `minHeight_pos_iff_linearIndependent`,
  `minHeight_eq_zero_of_not_linearIndependent`, `minHeight_mul_le_parallelepipedVol`,
  `minHeight_eq_inf_div`, `minHeight_eq_div_sup`, `minHeight_eq_one_of_orthonormal`.
- Core geometric theorems (`InnerProductSpace`):
  `exists_tuple_minHeight_ge_of_not_subset_thickening`,
  `abs_le_norm_div_minHeight_of_sum_eq`, `abs_coord_le_norm_div_minHeight`,
  `exists_wedge_sum_of_minHeight_ge`.
- Concrete witnesses (`InnerProductSpace`):
  `minHeight_euclideanSpace_basisFun`, `minHeight_repeated_fin_two`,
  `abs_coord_le_norm_div_minHeight_sharp`, `exists_tuple_minHeight_ge_unitSphere`.

## References

* Enrico Le Donne, Luca Nalon, *Euclidean rectifiability of sub-Finsler spheres in free-Carnot
  groups of step 2*, arXiv:2403.10196 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module Metric MeasureTheory
open scoped RealInnerProductSpace

namespace InnerProductSpace

/-! ### 1. Parallelotope volume and base-times-height formula -/

section ParallelepipedVol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `m`-dimensional parallelotope volume of an `m`-tuple `a : Fin m → E` in a real inner
product space, defined as the square root of the determinant of its Gram matrix `Matrix.gram ℝ a`.
For `m = 0`, this equals `1`. -/
noncomputable def parallelepipedVol {m : ℕ} (a : Fin m → E) : ℝ :=
  Real.sqrt ((Matrix.gram ℝ a).det)

/-- Definitional unfolding of `InnerProductSpace.parallelepipedVol`. -/
theorem parallelepipedVol_def {m : ℕ} (a : Fin m → E) :
    parallelepipedVol a = Real.sqrt ((Matrix.gram ℝ a).det) := rfl

private lemma det_gram_nonneg {m : ℕ} (a : Fin m → E) : 0 ≤ (Matrix.gram ℝ a).det :=
  (Matrix.posSemidef_gram ℝ a).det_nonneg

/-- Parallelotope volume is always nonnegative. -/
theorem parallelepipedVol_nonneg {m : ℕ} (a : Fin m → E) : 0 ≤ parallelepipedVol a :=
  Real.sqrt_nonneg _

/-- The square of the parallelotope volume equals the Gram determinant. -/
theorem parallelepipedVol_sq {m : ℕ} (a : Fin m → E) :
    parallelepipedVol a ^ 2 = (Matrix.gram ℝ a).det :=
  Real.sq_sqrt (det_gram_nonneg a)

/-- Parallelotope volume varies continuously with the generating tuple `a : Fin m → E`. -/
@[continuity, fun_prop]
theorem continuous_parallelepipedVol {m : ℕ} :
    Continuous (parallelepipedVol (E := E) (m := m)) :=
  Real.continuous_sqrt.comp <| Continuous.matrix_det <|
    continuous_matrix fun i j ↦ (continuous_apply i).inner (continuous_apply j)

/-- The `0`-dimensional parallelotope volume of any `Fin 0 → E` tuple equals `1`. -/
@[simp]
theorem parallelepipedVol_fin_zero (a : Fin 0 → E) : parallelepipedVol a = 1 := by
  simp [parallelepipedVol_def]

/-- The `0`-dimensional parallelotope volume at `(0 : Fin 0 → E)` equals `1`. -/
theorem parallelepipedVol_zero : parallelepipedVol (0 : Fin 0 → E) = 1 :=
  parallelepipedVol_fin_zero 0

/-- The `1`-dimensional parallelotope volume of a single vector equals its norm. -/
@[simp]
theorem parallelepipedVol_fin_one (a : Fin 1 → E) : parallelepipedVol a = ‖a 0‖ := by
  rw [parallelepipedVol_def, Matrix.det_fin_one, Matrix.gram_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Parallelotope volume is invariant under permuting the tuple. -/
theorem parallelepipedVol_perm {m : ℕ} (a : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    parallelepipedVol (a ∘ σ) = parallelepipedVol a := by
  have hsub : Matrix.gram ℝ (a ∘ σ) = (Matrix.gram ℝ a).submatrix σ σ := rfl
  rw [parallelepipedVol_def, hsub, Matrix.det_submatrix_equiv_self σ, ← parallelepipedVol_def]

/-- Parallelotope volume is strictly positive if and only if the tuple is linearly independent. -/
theorem parallelepipedVol_pos_iff_linearIndependent {m : ℕ} (a : Fin m → E) :
    0 < parallelepipedVol a ↔ LinearIndependent ℝ a := by
  rw [parallelepipedVol_def, Real.sqrt_pos, lt_iff_le_and_ne,
    and_iff_right (det_gram_nonneg a), ne_comm, Matrix.det_gram_ne_zero_iff_linearIndependent]

/-- A linearly dependent tuple has zero parallelotope volume. -/
theorem parallelepipedVol_eq_zero_of_not_linearIndependent {m : ℕ} {a : Fin m → E}
    (ha : ¬ LinearIndependent ℝ a) : parallelepipedVol a = 0 :=
  le_antisymm (not_lt.mp ((parallelepipedVol_pos_iff_linearIndependent a).not.mpr ha))
    (parallelepipedVol_nonneg a)

/-- An orthonormal tuple has parallelotope volume `1`. -/
theorem parallelepipedVol_eq_one_of_orthonormal {m : ℕ} {a : Fin m → E}
    (ha : Orthonormal ℝ a) : parallelepipedVol a = 1 := by
  rw [parallelepipedVol_def, Matrix.gram_eq_one_iff_orthonormal.mpr ha, Matrix.det_one,
    Real.sqrt_one]

/-- In a finite-dimensional real inner product space, the parallelotope volume of `a : Fin m → E`
equals the norm of the exterior product `exteriorPower.ιMulti ℝ m a`. -/
theorem parallelepipedVol_eq_norm_ιMulti [FiniteDimensional ℝ E] {m : ℕ} (a : Fin m → E) :
    parallelepipedVol a = ‖exteriorPower.ιMulti ℝ m a‖ := by
  rw [parallelepipedVol_def, ← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The `m`-dimensional Euclidean Hausdorff measure of `parallelepiped a` equals
`ENNReal.ofReal (parallelepipedVol a)`. -/
theorem parallelepipedVol_eq_euclideanHausdorffMeasure [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (a : Fin m → E) :
    ENNReal.ofReal (parallelepipedVol a) = μHE[m] (parallelepiped ℝ a) := by
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] E := b.toBasis.constr ℝ a
  have hfa : f ∘ b = a := by
    ext i
    simp [f]
  have himg : f '' parallelepiped ℝ b = parallelepiped ℝ a := by
    rw [image_parallelepiped, hfa]
  have hnorm : f.normDet = parallelepipedVol a := by
    have hgram := f.normDet_sq_eq_det_gram b
    have hsq : f.normDet ^ 2 = (Matrix.gram ℝ a).det := by
      have hcomp : (fun i : Fin m ↦ f (b i)) = a := hfa
      simpa [hcomp] using hgram
    rw [← Real.sqrt_sq f.normDet_nonneg, hsq, ← parallelepipedVol_def]
  have hm := f.euclideanHausdorffMeasure_image_eq_normDet_mul_volume (parallelepiped ℝ b)
  rw [finrank_euclideanSpace_fin, himg, hnorm, b.volume_parallelepiped, mul_one] at hm
  exact hm.symm

private lemma det_updateRow_add_sum_succAbove {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1))
    (u : Fin (m + 1) → ℝ) (s : Finset (Fin m)) (c : Fin m → ℝ) :
    (M.updateRow j (u + ∑ k ∈ s, c k • M (j.succAbove k))).det = (M.updateRow j u).det := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← add_assoc, add_right_comm u, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero (j.succAbove_ne k), mul_zero,
      add_zero, ih]

private lemma det_updateCol_add_sum_succAbove {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1))
    (u : Fin (m + 1) → ℝ) (c : Fin m → ℝ) :
    (M.updateCol j (u + ∑ k : Fin m, c k • M.col (j.succAbove k))).det =
      (M.updateCol j u).det := by
  rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose]
  nth_rw 2 [← Matrix.det_transpose]
  rw [← Matrix.updateRow_transpose]
  have hrow :
      (M.transpose.updateRow j (u + ∑ k : Fin m, c k • M.col (j.succAbove k))).det =
        (M.transpose.updateRow j u).det := by
    convert det_updateRow_add_sum_succAbove M.transpose j u Finset.univ c using 3
    ext i
    simp [Matrix.col]
  exact hrow

private lemma infDist_submodule_eq_norm_sub_starProjection
    (W : Submodule ℝ E) [FiniteDimensional ℝ W] (x : E) :
    Metric.infDist x (W : Set E) = ‖x - W.starProjection x‖ := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  rw [← W.dist_starProjection_eq_infDist x, dist_eq_norm]

private lemma infDist_span_range_eq_norm_of_forall_inner_eq_zero {ι : Type*} [Finite ι]
    (v : E) (u : ι → E) (h : ∀ i, ⟪v, u i⟫ = 0) :
    Metric.infDist v (Submodule.span ℝ (Set.range u) : Set E) = ‖v‖ := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have horth : v ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal']
    intro w hw
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun _ _ _ _ hw₁ hw₂ ↦ by rw [inner_add_right, hw₁, hw₂, add_zero])
      (fun r _ _ hw₁ ↦ by rw [inner_smul_right, hw₁, mul_zero]) hw
    obtain ⟨i, rfl⟩ := hy
    exact h i
  rw [infDist_submodule_eq_norm_sub_starProjection W v,
    W.starProjection_apply_eq_zero_iff.mpr horth, sub_zero]

/-- **Base-times-height identity for parallelotope volume**: for every `(m + 1)`-tuple
`a : Fin (m + 1) → E` and every index `j : Fin (m + 1)`, the volume `parallelepipedVol a`
equals the distance from `a j` to the span of the remaining `m` vectors times the
`m`-dimensional volume of those remaining vectors. -/
theorem parallelepipedVol_eq_infDist_mul {m : ℕ} (a : Fin (m + 1) → E) (j : Fin (m + 1)) :
    parallelepipedVol a =
      Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E) *
        parallelepipedVol (a ∘ j.succAbove) := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range (a ∘ j.succAbove))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let p : E := W.starProjection (a j)
  let h : E := a j - p
  have hpW : p ∈ W := W.starProjection_apply_mem (a j)
  have hhW : h ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (a j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hpW
  have haj : a j = h + ∑ k : Fin m, c k • a (j.succAbove k) := by
    simp [h, p, ← hc]
  let a' : Fin (m + 1) → E := Function.update a j h
  have ha'j : a' j = h := Function.update_self j h a
  have ha'_ne : ∀ i : Fin (m + 1), i ≠ j → a' i = a i := fun i hi ↦ Function.update_of_ne hi h a
  have ha'_succ : a' ∘ j.succAbove = a ∘ j.succAbove := by
    ext k
    exact ha'_ne (j.succAbove k) (j.succAbove_ne k)
  let G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.gram ℝ a
  let u₁ : Fin (m + 1) → ℝ := fun l ↦ ⟪h, a l⟫
  let G₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := G.updateRow j u₁
  have hG_eq : G = G.updateRow j (u₁ + ∑ k : Fin m, c k • G (j.succAbove k)) := by
    ext i l
    by_cases hi : i = j
    · rw [hi, Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply]
      simp only [G, Matrix.gram_apply, u₁, haj, inner_add_left, sum_inner, Pi.smul_apply,
        smul_eq_mul, inner_smul_left, starRingEnd_apply, star_trivial]
    · simp [G, hi]
  have hdet₁ : G.det = G₁.det := by
    conv_lhs => rw [hG_eq]
    exact det_updateRow_add_sum_succAbove G j u₁ Finset.univ c
  let u₂ : Fin (m + 1) → ℝ := fun i ↦ ⟪a' i, h⟫
  have hG₁_eq : G₁ = G₁.updateCol j (u₂ + ∑ k : Fin m, c k • G₁.col (j.succAbove k)) := by
    ext i l
    by_cases hl : l = j
    · rw [hl, Matrix.updateCol_self, Pi.add_apply, Finset.sum_apply]
      by_cases hi : i = j
      · rw [hi]
        simp only [G₁, Matrix.updateRow_self, u₁, u₂, ha'j, haj, inner_add_right, inner_sum,
          Pi.smul_apply, smul_eq_mul, Matrix.col_apply, inner_smul_right]
      · simp only [G₁, Matrix.updateRow_ne hi, G, Matrix.gram_apply, u₂, ha'_ne i hi, haj,
          inner_add_right, inner_sum, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
          inner_smul_right]
    · simp [hl]
  have hG₁_upd : G₁.updateCol j u₂ = Matrix.gram ℝ a' := by
    ext i l
    by_cases hl : l = j
    · rw [hl]
      simp [u₂, Matrix.gram_apply, ha'j]
    · rw [Matrix.updateCol_ne hl, Matrix.gram_apply, ha'_ne l hl]
      by_cases hi : i = j
      · rw [hi, ha'j]
        simp [G₁, u₁]
      · rw [ha'_ne i hi]
        simp [G₁, hi, G]
  have hdet₂ : G₁.det = (Matrix.gram ℝ a').det := by
    calc
      G₁.det = (G₁.updateCol j (u₂ + ∑ k : Fin m, c k • G₁.col (j.succAbove k))).det := by
        rw [← hG₁_eq]
      _ = (G₁.updateCol j u₂).det := det_updateCol_add_sum_succAbove G₁ j u₂ c
      _ = (Matrix.gram ℝ a').det := by rw [hG₁_upd]
  have hrow_zero : ∀ col : Fin (m + 1), col ≠ j → (Matrix.gram ℝ a') j col = 0 := by
    intro col hcol
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hcol
    have hmem : a (j.succAbove k) ∈ W := Submodule.subset_span ⟨k, rfl⟩
    have hinner := (Submodule.mem_orthogonal' W h).mp hhW (a (j.succAbove k)) hmem
    rw [Matrix.gram_apply, ha'j, ha'_ne _ (j.succAbove_ne k)]
    exact hinner
  have hdet_gram :
      (Matrix.gram ℝ a).det = ‖h‖ ^ 2 * (Matrix.gram ℝ (a ∘ j.succAbove)).det := by
    calc
      (Matrix.gram ℝ a).det = (Matrix.gram ℝ a').det := hdet₁.trans hdet₂
      _ = ∑ col : Fin (m + 1), (-1 : ℝ) ^ (j + col : ℕ) * (Matrix.gram ℝ a') j col *
          ((Matrix.gram ℝ a').submatrix j.succAbove col.succAbove).det :=
        Matrix.det_succ_row (Matrix.gram ℝ a') j
      _ = (-1 : ℝ) ^ (j + j : ℕ) * (Matrix.gram ℝ a') j j *
          ((Matrix.gram ℝ a').submatrix j.succAbove j.succAbove).det := by
        refine Finset.sum_eq_single j (fun col _ hcol ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)
        simp only [hrow_zero col hcol, mul_zero, zero_mul]
      _ = ‖h‖ ^ 2 * (Matrix.gram ℝ (a ∘ j.succAbove)).det := by
        have hpow : (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = 1 := by
          rw [← two_mul]
          exact Even.neg_one_pow (even_two_mul _)
        have hsub :
            (Matrix.gram ℝ a').submatrix j.succAbove j.succAbove =
              Matrix.gram ℝ (a ∘ j.succAbove) := by
          change Matrix.gram ℝ (a' ∘ j.succAbove) = Matrix.gram ℝ (a ∘ j.succAbove)
          rw [ha'_succ]
        rw [hpow, one_mul, Matrix.gram_apply, ha'j, real_inner_self_eq_norm_sq, hsub]
  rw [parallelepipedVol_def, hdet_gram, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    ← parallelepipedVol_def, infDist_submodule_eq_norm_sub_starProjection W (a j)]

end ParallelepipedVol

/-! ### 2. Minimal height of a tuple of vectors -/

section MinHeight

private lemma range_comp_perm_succAbove {α : Type*} {m : ℕ} (a : Fin (m + 1) → α)
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    Set.range ((a ∘ σ) ∘ j.succAbove) = Set.range (a ∘ (σ j).succAbove) := by
  ext x
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (σ.injective.ne (j.succAbove_ne k))
    exact ⟨l, by rw [hl]⟩
  · rintro ⟨k, rfl⟩
    have hne : σ.symm ((σ j).succAbove k) ≠ j := by
      intro heq
      have h := congrArg σ heq
      rw [σ.apply_symm_apply] at h
      exact (σ j).succAbove_ne k h
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨l, by rw [hl, σ.apply_symm_apply]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The minimal height of an `m`-tuple `a : Fin m → E`: for `m = 0`, it is `1`; for
`m = k + 1`, it is the minimum over `j : Fin (k + 1)` of the distance from `a j` to the linear
span of the remaining vectors `a ∘ j.succAbove`. -/
noncomputable def minHeight {m : ℕ} (a : Fin m → E) : ℝ :=
  match m with
  | 0 => 1
  | _ + 1 =>
    Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E))

/-- Definitional unfolding of `InnerProductSpace.minHeight`. -/
theorem minHeight_def {m : ℕ} (a : Fin m → E) :
    minHeight a =
      match m with
      | 0 => 1
      | _ + 1 =>
        Finset.univ.inf' Finset.univ_nonempty
          (fun j ↦
            Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E)) :=
  rfl

/-- The minimal height of any `0`-tuple equals `1`. -/
@[simp]
theorem minHeight_fin_zero (a : Fin 0 → E) : minHeight a = 1 := rfl

/-- The minimal height of `(0 : Fin 0 → E)` equals `1`. -/
theorem minHeight_zero : minHeight (0 : Fin 0 → E) = 1 := rfl

/-- Expansion of `InnerProductSpace.minHeight` on a nonempty tuple `Fin (m + 1) → E`. -/
theorem minHeight_succ {m : ℕ} (a : Fin (m + 1) → E) :
    minHeight a =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E)) :=
  rfl

/-- Minimal height is always nonnegative. -/
theorem minHeight_nonneg {m : ℕ} (a : Fin m → E) : 0 ≤ minHeight a := by
  cases m with
  | zero => exact zero_le_one
  | succ k =>
    rw [minHeight_succ]
    exact Finset.le_inf' _ _ fun _ _ ↦ Metric.infDist_nonneg

/-- The minimal height of a `1`-tuple equals the norm of its sole vector. -/
@[simp]
theorem minHeight_fin_one (a : Fin 1 → E) : minHeight a = ‖a 0‖ := by
  rw [minHeight_succ]
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty
          (fun j : Fin 1 ↦
            Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E)) =
        Metric.infDist (a 0) (Submodule.span ℝ (Set.range (a ∘ (0 : Fin 1).succAbove)) : Set E) :=
    le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.le_inf' _ _ fun j _ ↦ by rw [Fin.eq_zero j])
  rw [hinf]
  have hrange : Set.range (a ∘ (0 : Fin 1).succAbove) = ∅ := Set.range_eq_empty _
  rw [hrange, Submodule.span_empty, Submodule.bot_coe, Metric.infDist_singleton, dist_zero_right]

/-- Minimal height is bounded above by every coordinate's distance to the span of the others. -/
theorem minHeight_le_infDist {m : ℕ} (a : Fin (m + 1) → E) (j : Fin (m + 1)) :
    minHeight a ≤ Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E) :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Characterization of lower bounds on `minHeight a` for a nonempty tuple. -/
theorem le_minHeight_iff {m : ℕ} (a : Fin (m + 1) → E) {r : ℝ} :
    r ≤ minHeight a ↔
      ∀ j : Fin (m + 1),
        r ≤ Metric.infDist (a j) (Submodule.span ℝ (Set.range (a ∘ j.succAbove)) : Set E) := by
  simp [minHeight_succ, Finset.le_inf'_iff]

/-- Minimal height is invariant under permuting the tuple. -/
theorem minHeight_perm {m : ℕ} (a : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    minHeight (a ∘ σ) = minHeight a := by
  cases m with
  | zero => simp
  | succ k =>
    refine le_antisymm ?_ ?_
    · rw [le_minHeight_iff]
      intro j
      have hle := minHeight_le_infDist (a ∘ σ) (σ.symm j)
      rw [Function.comp_apply, σ.apply_symm_apply, range_comp_perm_succAbove,
        σ.apply_symm_apply] at hle
      exact hle
    · rw [le_minHeight_iff]
      intro j
      have hle := minHeight_le_infDist a (σ j)
      rw [range_comp_perm_succAbove]
      exact hle

/-- Minimal height is strictly positive if and only if the tuple is linearly independent. -/
theorem minHeight_pos_iff_linearIndependent {m : ℕ} (a : Fin m → E) :
    0 < minHeight a ↔ LinearIndependent ℝ a := by
  cases m with
  | zero =>
    simp
  | succ k =>
    have hpos_iff :
        0 < minHeight a ↔
          ∀ j : Fin (k + 1), a j ∉ Submodule.span ℝ (Set.range (a ∘ j.succAbove)) := by
      rw [minHeight_succ, Finset.lt_inf'_iff]
      simp only [Finset.mem_univ, forall_true_left]
      refine forall_congr' fun j ↦ ?_
      let W : Submodule ℝ E := Submodule.span ℝ (Set.range (a ∘ j.succAbove))
      have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
      rw [infDist_submodule_eq_norm_sub_starProjection W (a j), norm_pos_iff, sub_ne_zero,
        ne_comm, ne_eq, W.starProjection_eq_self_iff]
    rw [hpos_iff]
    constructor
    · intro hnot
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      by_contra hcj
      have hmem : a j ∈ Submodule.span ℝ (Set.range (a ∘ j.succAbove)) := by
        have hsum : ∑ i : Fin k, (-(c j)⁻¹ * c (j.succAbove i)) • a (j.succAbove i) = a j := by
          have h0 := congrArg (fun v : E ↦ -(c j)⁻¹ • v) hc
          rw [smul_zero, Finset.smul_sum, Fin.sum_univ_succAbove _ j] at h0
          have h0' :
              -a j + ∑ i : Fin k, (-(c j)⁻¹ * c (j.succAbove i)) • a (j.succAbove i) = 0 := by
            simpa [smul_smul, neg_mul, inv_mul_cancel₀ hcj, neg_smul, one_smul] using h0
          exact (neg_add_eq_zero.mp h0').symm
        rw [← hsum]
        exact Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
      exact hnot j hmem
    · intro hli j hmem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
      let d : Fin (k + 1) → ℝ := Fin.insertNth j (-1) c
      have hd : ∑ i : Fin (k + 1), d i • a i = 0 := by
        rw [Fin.sum_univ_succAbove _ j]
        have hsum : ∑ i : Fin k, c i • a (j.succAbove i) = a j := hc
        simp only [d, Fin.insertNth_apply_same, neg_one_smul, Fin.insertNth_apply_succAbove]
        rw [hsum, neg_add_cancel]
      have hdj := Fintype.linearIndependent_iff.mp hli d hd j
      simp [d] at hdj

/-- A linearly dependent tuple has zero minimal height. -/
theorem minHeight_eq_zero_of_not_linearIndependent {m : ℕ} {a : Fin m → E}
    (ha : ¬ LinearIndependent ℝ a) : minHeight a = 0 :=
  le_antisymm (not_lt.mp ((minHeight_pos_iff_linearIndependent a).not.mpr ha)) (minHeight_nonneg a)

/-- An orthonormal tuple has minimal height `1`. -/
theorem minHeight_eq_one_of_orthonormal {m : ℕ} {a : Fin m → E} (ha : Orthonormal ℝ a) :
    minHeight a = 1 := by
  cases m with
  | zero => exact minHeight_fin_zero a
  | succ k =>
    refine le_antisymm ?_ ?_
    · have hle := minHeight_le_infDist a 0
      have hdist :
          Metric.infDist (a 0)
              (Submodule.span ℝ (Set.range (a ∘ (0 : Fin (k + 1)).succAbove)) : Set E) ≤
            1 := by
        calc
          Metric.infDist (a 0) _ ≤ dist (a 0) 0 :=
            Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)
          _ = ‖a 0‖ := dist_zero_right _
          _ = 1 := ha.norm_eq_one 0
      exact hle.trans hdist
    · rw [le_minHeight_iff]
      intro j
      rw [infDist_span_range_eq_norm_of_forall_inner_eq_zero (a j) (a ∘ j.succAbove)
        fun i ↦ ha.inner_eq_zero (j.succAbove_ne i).symm, ha.norm_eq_one j]

/-- For every `(m + 1)`-tuple `a` and every `j : Fin (m + 1)`, the minimal height times the
`m`-dimensional volume of the remaining vectors is at most the total parallelotope volume. -/
theorem minHeight_mul_le_parallelepipedVol {m : ℕ} (a : Fin (m + 1) → E) (j : Fin (m + 1)) :
    minHeight a * parallelepipedVol (a ∘ j.succAbove) ≤ parallelepipedVol a := by
  rw [parallelepipedVol_eq_infDist_mul a j]
  exact mul_le_mul_of_nonneg_right (minHeight_le_infDist a j) (parallelepipedVol_nonneg _)

/-- For a linearly independent tuple `a : Fin (m + 1) → E`, the minimal height equals the
minimum over `j` of the ratio `parallelepipedVol a / parallelepipedVol (a ∘ j.succAbove)`. -/
theorem minHeight_eq_inf_div {m : ℕ} {a : Fin (m + 1) → E} (ha : LinearIndependent ℝ a) :
    minHeight a =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : Fin (m + 1) ↦ parallelepipedVol a / parallelepipedVol (a ∘ j.succAbove)) := by
  rw [minHeight_succ]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
  have hli : LinearIndependent ℝ (a ∘ j.succAbove) := ha.comp _ j.succAbove_right_injective
  have hpos : 0 < parallelepipedVol (a ∘ j.succAbove) :=
    (parallelepipedVol_pos_iff_linearIndependent _).mpr hli
  rw [parallelepipedVol_eq_infDist_mul a j, mul_div_cancel_right₀ _ hpos.ne']

/-- For a linearly independent tuple `a : Fin (m + 1) → E`, the minimal height equals
`parallelepipedVol a / max_j parallelepipedVol (a ∘ j.succAbove)`. -/
theorem minHeight_eq_div_sup {m : ℕ} {a : Fin (m + 1) → E} (ha : LinearIndependent ℝ a) :
    minHeight a =
      parallelepipedVol a /
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (m + 1) ↦ parallelepipedVol (a ∘ j.succAbove)) := by
  have hli : ∀ j : Fin (m + 1), 0 < parallelepipedVol (a ∘ j.succAbove) := fun j ↦
    (parallelepipedVol_pos_iff_linearIndependent _).mpr (ha.comp _ j.succAbove_right_injective)
  have hsup_pos :
      0 < Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m + 1) ↦ parallelepipedVol (a ∘ j.succAbove)) :=
    lt_of_lt_of_le (hli 0)
      (Finset.le_sup' (fun j : Fin (m + 1) ↦ parallelepipedVol (a ∘ j.succAbove))
        (Finset.mem_univ (0 : Fin (m + 1))))
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hsup_pos]
    obtain ⟨j₀, _, hj₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin (m + 1) ↦ parallelepipedVol (a ∘ j.succAbove))
    rw [hj₀]
    exact minHeight_mul_le_parallelepipedVol a j₀
  · rw [le_minHeight_iff]
    intro j
    have hj_le :=
      Finset.le_sup' (fun k : Fin (m + 1) ↦ parallelepipedVol (a ∘ k.succAbove)) (Finset.mem_univ j)
    rw [parallelepipedVol_eq_infDist_mul a j]
    exact div_le_of_le_mul₀ hsup_pos.le Metric.infDist_nonneg
      (mul_le_mul_of_nonneg_left hj_le Metric.infDist_nonneg)

end MinHeight

/-! ### 3. Maximal-height tuples, coordinate bounds, and wedge decomposition -/

section CoreTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma exists_submodule_ge_finrank_eq [FiniteDimensional ℝ E]
    (Q : Submodule ℝ E) {m : ℕ} (hQm : Module.finrank ℝ Q ≤ m) (hm : m ≤ Module.finrank ℝ E) :
    ∃ P : Submodule ℝ E, Q ≤ P ∧ Module.finrank ℝ P = m := by
  have horth : Module.finrank ℝ Q + Module.finrank ℝ Qᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal Q
  have hle : m - Module.finrank ℝ Q ≤ Module.finrank ℝ Qᗮ := by omega
  let b : Module.Basis (Fin (Module.finrank ℝ Qᗮ)) ℝ Qᗮ := Module.finBasis ℝ Qᗮ
  let f : Fin (m - Module.finrank ℝ Q) → Qᗮ := fun i ↦ b (Fin.castLE hle i)
  have hf : LinearIndependent ℝ f := b.linearIndependent.comp _ (Fin.castLE_injective hle)
  let R₀ : Submodule ℝ Qᗮ := Submodule.span ℝ (Set.range f)
  let R : Submodule ℝ E := R₀.map Qᗮ.subtype
  have hR : Module.finrank ℝ R = m - Module.finrank ℝ Q := by
    rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]
  have hRQ : R ≤ Qᗮ := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hdisj : Disjoint Q R := Q.orthogonal_disjoint.mono_right hRQ
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q R
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hR] at hsup
  refine ⟨Q ⊔ R, le_sup_left, ?_⟩
  omega

/-- **Existence of maximal-height tuples** (`mindelta`): if `Γ ⊆ E` is compact in a
finite-dimensional real inner product space, `0 < δ`, `m ≤ Module.finrank ℝ E`, and `Γ` is not
contained in the open `δ`-neighborhood of any `m`-dimensional subspace `P ≤ E` (in the sense that
every such `P` leaves at least one point of `Γ` at distance `≥ δ`), then `Γ` contains an
`(m + 1)`-tuple `x` with `δ ≤ minHeight x`. -/
theorem exists_tuple_minHeight_ge_of_not_subset_thickening [FiniteDimensional ℝ E]
    {m : ℕ} (hm : m ≤ Module.finrank ℝ E) {Γ : Set E} (hΓ : IsCompact Γ) {δ : ℝ} (hδ : 0 < δ)
    (hnot : ∀ P : Submodule ℝ E, Module.finrank ℝ P = m →
      ∃ x ∈ Γ, δ ≤ Metric.infDist x (P : Set E)) :
    ∃ x : Fin (m + 1) → E, (∀ i, x i ∈ Γ) ∧ δ ≤ minHeight x := by
  have hexists : ∀ k ≤ m, ∃ y : Fin k → E, (∀ i, y i ∈ Γ) ∧ LinearIndependent ℝ y := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨y, hyΓ, hyli⟩ := ih (Nat.le_of_succ_le hk)
      let Q : Submodule ℝ E := Submodule.span ℝ (Set.range y)
      have hQrank : Module.finrank ℝ Q = k := by
        rw [finrank_span_eq_card hyli, Fintype.card_fin]
      obtain ⟨P, hQP, hPrank⟩ :=
        exists_submodule_ge_finrank_eq Q (by omega) hm
      obtain ⟨z, hzΓ, hzP⟩ := hnot P hPrank
      have hzQ : δ ≤ Metric.infDist z (Q : Set E) :=
        hzP.trans (Metric.infDist_le_infDist_of_subset hQP ⟨0, Q.zero_mem⟩)
      have hz_notMem : z ∉ Q := by
        have hpos : 0 < Metric.infDist z (Q : Set E) := hδ.trans_le hzQ
        exact (Q.isClosed_of_finiteDimensional.notMem_iff_infDist_pos ⟨0, Q.zero_mem⟩).mpr hpos
      refine ⟨Fin.snoc y z, fun i ↦ ?_, hyli.finSnoc hz_notMem⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hzΓ
      · simpa using hyΓ j
  obtain ⟨y₀, hy₀Γ, hy₀li⟩ := hexists m le_rfl
  let S : Set (Fin m → E) := Set.pi Set.univ (fun _ ↦ Γ)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ ↦ hΓ
  have hy₀S : y₀ ∈ S := fun i _ ↦ hy₀Γ i
  obtain ⟨y, hyS, hy_max⟩ :=
    hS_compact.exists_isMaxOn ⟨y₀, hy₀S⟩ (continuous_parallelepipedVol.continuousOn)
  have hy_pos : 0 < parallelepipedVol y :=
    lt_of_lt_of_le ((parallelepipedVol_pos_iff_linearIndependent y₀).mpr hy₀li) (hy_max hy₀S)
  have hyli : LinearIndependent ℝ y := (parallelepipedVol_pos_iff_linearIndependent y).mp hy_pos
  let P : Submodule ℝ E := Submodule.span ℝ (Set.range y)
  have hPrank : Module.finrank ℝ P = m := by
    rw [finrank_span_eq_card hyli, Fintype.card_fin]
  obtain ⟨z, hzΓ, hzP⟩ := hnot P hPrank
  let x : Fin (m + 1) → E := Fin.snoc y z
  have hxΓ : ∀ i, x i ∈ Γ := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [x] using hzΓ
    · simpa [x] using hyS j (Set.mem_univ j)
  have hx_last : x ∘ (Fin.last m).succAbove = y := by
    ext i
    simp [x, Fin.succAbove_last]
  have hx_vol_last : parallelepipedVol x = Metric.infDist z (P : Set E) * parallelepipedVol y := by
    have h := parallelepipedVol_eq_infDist_mul x (Fin.last m)
    rw [hx_last] at h
    simpa [x, P] using h
  have hx_vol_pos : 0 < parallelepipedVol x := by
    rw [hx_vol_last]
    exact mul_pos (hδ.trans_le hzP) hy_pos
  refine ⟨x, hxΓ, ?_⟩
  rw [le_minHeight_iff]
  intro j
  have hxjS : x ∘ j.succAbove ∈ S := fun k _ ↦ hxΓ (j.succAbove k)
  have hle_vol : parallelepipedVol (x ∘ j.succAbove) ≤ parallelepipedVol y := hy_max hxjS
  have hpos_j : 0 < parallelepipedVol (x ∘ j.succAbove) := by
    by_contra hnot_pos
    have hzero : parallelepipedVol (x ∘ j.succAbove) = 0 :=
      le_antisymm (not_lt.mp hnot_pos) (parallelepipedVol_nonneg _)
    have hx_zero : parallelepipedVol x = 0 := by
      rw [parallelepipedVol_eq_infDist_mul x j, hzero, mul_zero]
    exact hx_vol_pos.ne' hx_zero
  have hmul :
      δ * parallelepipedVol (x ∘ j.succAbove) ≤
        Metric.infDist (x j) (Submodule.span ℝ (Set.range (x ∘ j.succAbove)) : Set E) *
          parallelepipedVol (x ∘ j.succAbove) := by
    calc
      δ * parallelepipedVol (x ∘ j.succAbove) ≤ δ * parallelepipedVol y :=
        mul_le_mul_of_nonneg_left hle_vol hδ.le
      _ ≤ Metric.infDist z (P : Set E) * parallelepipedVol y :=
        mul_le_mul_of_nonneg_right hzP (parallelepipedVol_nonneg y)
      _ = parallelepipedVol x := hx_vol_last.symm
      _ = Metric.infDist (x j) (Submodule.span ℝ (Set.range (x ∘ j.succAbove)) : Set E) *
          parallelepipedVol (x ∘ j.succAbove) := parallelepipedVol_eq_infDist_mul x j
  exact le_of_mul_le_mul_right hmul hpos_j

/-- **Coordinate bound in terms of minimal height** (linear-combination form): if
`0 < minHeight a`, then every coordinate `c j` of `w = ∑ i, c i • a i` satisfies
`|c j| ≤ ‖w‖ / minHeight a`. -/
theorem abs_le_norm_div_minHeight_of_sum_eq {m : ℕ} {a : Fin m → E} (ha : 0 < minHeight a)
    (c : Fin m → ℝ) (j : Fin m) :
    |c j| ≤ ‖∑ i, c i • a i‖ / minHeight a := by
  cases m with
  | zero => exact j.elim0
  | succ k =>
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range (a ∘ j.succAbove))
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    let u : E := ∑ i : Fin k, c (j.succAbove i) • a (j.succAbove i)
    have hu : -u ∈ W :=
      W.neg_mem (Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩)
    have hsplit : c j • a j + u = ∑ i : Fin (k + 1), c i • a i :=
      (Fin.sum_univ_succAbove (fun i ↦ c i • a i) j).symm
    have hdist_le : Metric.infDist (c j • a j) (W : Set E) ≤ ‖∑ i, c i • a i‖ := by
      calc
        Metric.infDist (c j • a j) (W : Set E) ≤ dist (c j • a j) (-u) :=
          Metric.infDist_le_dist_of_mem hu
        _ = ‖c j • a j + u‖ := by rw [dist_eq_norm, sub_neg_eq_add]
        _ = ‖∑ i, c i • a i‖ := by rw [hsplit]
    have hscale :
        Metric.infDist (c j • a j) (W : Set E) = |c j| * Metric.infDist (a j) (W : Set E) := by
      rw [infDist_submodule_eq_norm_sub_starProjection,
        infDist_submodule_eq_norm_sub_starProjection, map_smul, ← smul_sub, norm_smul,
        Real.norm_eq_abs]
    rw [le_div_iff₀ ha]
    calc
      |c j| * minHeight a ≤ |c j| * Metric.infDist (a j) (W : Set E) :=
        mul_le_mul_of_nonneg_left (minHeight_le_infDist a j) (abs_nonneg _)
      _ = Metric.infDist (c j • a j) (W : Set E) := hscale.symm
      _ ≤ ‖∑ i, c i • a i‖ := hdist_le

/-- **Coordinate bound in terms of minimal height** (`minspan`): if `0 < minHeight a` and
`w ∈ Submodule.span ℝ (Set.range a)`, then there exists a unique tuple of coordinates
`c : Fin m → ℝ` such that `w = ∑ j, c j • a j` and `∀ j, |c j| ≤ ‖w‖ / minHeight a`. -/
theorem abs_coord_le_norm_div_minHeight {m : ℕ} {a : Fin m → E} (ha : 0 < minHeight a)
    {w : E} (hw : w ∈ Submodule.span ℝ (Set.range a)) :
    ∃! c : Fin m → ℝ, w = ∑ j, c j • a j ∧ ∀ j, |c j| ≤ ‖w‖ / minHeight a := by
  have hli : LinearIndependent ℝ a := (minHeight_pos_iff_linearIndependent a).mp ha
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  refine ⟨c, ⟨hc.symm, fun j ↦ ?_⟩, fun c' ⟨hc', _⟩ ↦ ?_⟩
  · simpa [hc] using abs_le_norm_div_minHeight_of_sum_eq ha c j
  · have hdiff : ∑ j, (c' j - c j) • a j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc, ← hc', sub_self]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun i ↦ c' i - c i) hdiff j)

/-- **Bivector decomposition with minimal-height bound** (`lemmawedge`): in a finite-dimensional
real inner product space of dimension `n ≥ 1`, if an `(n - 1)`-tuple `x : Fin (n - 1) → E`
satisfies `ε ≤ minHeight x` with `0 < ε`, then every bivector `Y : ⋀[ℝ]^2 E` decomposes as
`Y = ∑ j, exteriorPower.ιMulti ℝ 2 ![x j, v j]` with
`‖v j‖ ≤ Real.sqrt ((n.choose 2 : ℕ)) * ‖Y‖ / ε` for every `j`. -/
theorem exists_wedge_sum_of_minHeight_ge [FiniteDimensional ℝ E]
    (hn : 1 ≤ Module.finrank ℝ E)
    (x : Fin (Module.finrank ℝ E - 1) → E) {ε : ℝ} (hε : 0 < ε) (hx : ε ≤ minHeight x)
    (Y : ⋀[ℝ]^2 E) :
    ∃ v : Fin (Module.finrank ℝ E - 1) → E,
      Y = ∑ j, exteriorPower.ιMulti ℝ 2 ![x j, v j] ∧
        ∀ j, ‖v j‖ ≤ Real.sqrt ((Module.finrank ℝ E).choose 2 : ℕ) * ‖Y‖ / ε := by
  let n : ℕ := Module.finrank ℝ E
  by_cases hn1 : n = 1
  · have hsub : Subsingleton (⋀[ℝ]^2 E) := by
      rw [← Module.finrank_zero_iff (R := ℝ), exteriorPower.finrank_eq]
      simp [n, hn1]
    have hY : Y = 0 := Subsingleton.elim Y 0
    refine ⟨fun _ ↦ 0, ?_, fun j ↦ ?_⟩
    · have hj_empty : IsEmpty (Fin (Module.finrank ℝ E - 1)) := by
        change IsEmpty (Fin (n - 1))
        rw [hn1]
        exact Fin.isEmpty
      rw [hY, Finset.univ_eq_empty_iff.mpr hj_empty, Finset.sum_empty]
    · have hj_lt := j.isLt
      change (j : ℕ) < n - 1 at hj_lt
      omega
  · have hxpos : 0 < minHeight x := hε.trans_le hx
    have hxli : LinearIndependent ℝ x := (minHeight_pos_iff_linearIndependent x).mp hxpos
    let W : Submodule ℝ E := Submodule.span ℝ (Set.range x)
    have hWrank : Module.finrank ℝ W = n - 1 := by
      rw [finrank_span_eq_card hxli, Fintype.card_fin]
    let bW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (Fintype.equivFinOfCardEq (by simp [hWrank]))
    let s : Set (Fin n) := {i : Fin n | (i : ℕ) < n - 1}
    let v₀ : Fin n → E := fun i ↦ if hi : (i : ℕ) < n - 1 then (bW ⟨i, hi⟩ : E) else 0
    have hv₀_apply : ∀ (i : Fin n) (hi : (i : ℕ) < n - 1), v₀ i = (bW ⟨i, hi⟩ : E) :=
      fun i hi ↦ by simp [v₀, hi]
    have hv₀_orth : Orthonormal ℝ (s.domRestrict v₀) := by
      rw [orthonormal_iff_ite]
      intro ⟨i, hi⟩ ⟨k, hk⟩
      have hi' : (i : ℕ) < n - 1 := hi
      have hk' : (k : ℕ) < n - 1 := hk
      simp only [Set.domRestrict_apply, hv₀_apply i hi', hv₀_apply k hk']
      have hsub : (⟨i, hi'⟩ : Fin (n - 1)) = ⟨k, hk'⟩ ↔ (⟨i, hi⟩ : s) = ⟨k, hk⟩ := by
        simp [Fin.ext_iff, Subtype.ext_iff]
      simpa [hsub] using bW.inner_eq_ite ⟨i, hi'⟩ ⟨k, hk'⟩
    obtain ⟨b, hb⟩ :=
      hv₀_orth.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n) (by simp [n])
    let B : OrthonormalBasis (Set.powersetCard (Fin n) 2) ℝ (⋀[ℝ]^2 E) := b.exteriorPower 2
    let idx0 (t : Set.powersetCard (Fin n) 2) : Fin n :=
      (Set.powersetCard.ofFinEmbEquiv.symm t) 0
    let idx1 (t : Set.powersetCard (Fin n) 2) : Fin n :=
      (Set.powersetCard.ofFinEmbEquiv.symm t) 1
    have hidx_lt : ∀ t : Set.powersetCard (Fin n) 2, (idx0 t : ℕ) < n - 1 := fun t ↦ by
      have h01 : idx0 t < idx1 t :=
        (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono (by decide : (0 : Fin 2) < 1)
      have h1n : (idx1 t : ℕ) < n := (idx1 t).isLt
      change (idx0 t : ℕ) < n - 1
      omega
    have hidx0_mem : ∀ t : Set.powersetCard (Fin n) 2, b (idx0 t) ∈ W := fun t ↦ by
      have ht_s : idx0 t ∈ s := hidx_lt t
      rw [hb (idx0 t) ht_s, hv₀_apply (idx0 t) (hidx_lt t)]
      exact (bW ⟨(idx0 t : ℕ), hidx_lt t⟩).property
    let c (t : Set.powersetCard (Fin n) 2) : Fin (n - 1) → ℝ :=
      Classical.choose (abs_coord_le_norm_div_minHeight hxpos (hidx0_mem t)).exists
    have hc_spec (t : Set.powersetCard (Fin n) 2) :
        b (idx0 t) = ∑ j, c t j • x j ∧ ∀ j, |c t j| ≤ ‖b (idx0 t)‖ / minHeight x :=
      Classical.choose_spec (abs_coord_le_norm_div_minHeight hxpos (hidx0_mem t)).exists
    let v : Fin (n - 1) → E := fun j ↦ ∑ t, (B.repr Y t * c t j) • b (idx1 t)
    refine ⟨v, ?_, fun j ↦ ?_⟩
    · have hB_eq : ∀ t : Set.powersetCard (Fin n) 2,
          B t = exteriorPower.ιMulti ℝ 2 ![b (idx0 t), b (idx1 t)] := fun t ↦ by
        change (b.exteriorPower 2) t = _
        rw [← (b.exteriorPower 2).coe_toBasis, b.toBasis_exteriorPower 2,
          exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        congr 1
        ext i
        fin_cases i <;> rfl
      have hY_sum : Y = ∑ t, B.repr Y t • B t := (B.sum_repr Y).symm
      calc
        Y = ∑ t, B.repr Y t • exteriorPower.ιMulti ℝ 2 ![b (idx0 t), b (idx1 t)] := by
          conv_lhs => rw [hY_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by rw [hB_eq t]
        _ = ∑ t, ∑ j, exteriorPower.ιMulti ℝ 2 ![x j, (B.repr Y t * c t j) • b (idx1 t)] := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hpair :
              ![b (idx0 t), b (idx1 t)] =
                Function.update ![0, b (idx1 t)] 0 (∑ j, c t j • x j) := by
            ext i
            fin_cases i
            · simpa using (hc_spec t).1
            · rfl
          rw [hpair, (exteriorPower.ιMulti ℝ 2).map_update_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(exteriorPower.ιMulti ℝ 2).map_update_smul]
          have hupd1 :
              Function.update ![0, b (idx1 t)] 0 (x j) =
                Function.update ![x j, 0] 1 (b (idx1 t)) := by
            ext i
            fin_cases i <;> rfl
          rw [smul_smul, hupd1, ← (exteriorPower.ιMulti ℝ 2).map_update_smul]
          congr 1
          ext i
          fin_cases i <;> rfl
        _ = ∑ j, ∑ t, exteriorPower.ιMulti ℝ 2 ![x j, (B.repr Y t * c t j) • b (idx1 t)] :=
          Finset.sum_comm
        _ = ∑ j, exteriorPower.ιMulti ℝ 2 ![x j, v j] := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hvj :
              ![x j, v j] =
                Function.update ![x j, 0] 1 (∑ t, (B.repr Y t * c t j) • b (idx1 t)) := by
            ext i
            fin_cases i <;> rfl
          rw [hvj, (exteriorPower.ιMulti ℝ 2).map_update_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1
          ext i
          fin_cases i <;> rfl
    · have hc_bd : ∀ t, |c t j| ≤ 1 / ε := fun t ↦ by
        calc
          |c t j| ≤ ‖b (idx0 t)‖ / minHeight x := (hc_spec t).2 j
          _ = 1 / minHeight x := by rw [b.norm_eq_one]
          _ ≤ 1 / ε := one_div_le_one_div_of_le hε hx
      have hcs :
          ∑ t : Set.powersetCard (Fin n) 2, |B.repr Y t| ≤
            Real.sqrt (n.choose 2 : ℕ) * ‖Y‖ := by
        have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun t : Set.powersetCard (Fin n) 2 ↦ |B.repr Y t|) (fun _ ↦ (1 : ℝ))
        have hsq : ∑ t : Set.powersetCard (Fin n) 2, |B.repr Y t| ^ 2 = ‖Y‖ ^ 2 := by
          simp_rw [sq_abs, B.repr_apply_apply]
          exact B.sum_sq_inner_right Y
        have hcard :
            (∑ _ : Set.powersetCard (Fin n) 2, (1 : ℝ) ^ 2) = (n.choose 2 : ℕ) := by
          rw [Finset.sum_congr rfl (fun _ _ ↦ one_pow 2), Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card, Set.powersetCard.card,
            Nat.card_eq_fintype_card, Fintype.card_fin]
        rw [hsq, Real.sqrt_sq (norm_nonneg Y), hcard, mul_comm] at h1
        simpa using h1
      calc
        ‖v j‖ ≤ ∑ t : Set.powersetCard (Fin n) 2, ‖(B.repr Y t * c t j) • b (idx1 t)‖ :=
          norm_sum_le _ _
        _ = ∑ t : Set.powersetCard (Fin n) 2, |B.repr Y t| * |c t j| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, abs_mul]
        _ ≤ ∑ t : Set.powersetCard (Fin n) 2, |B.repr Y t| * (1 / ε) :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hc_bd t) (abs_nonneg _)
        _ = (∑ t : Set.powersetCard (Fin n) 2, |B.repr Y t|) / ε := by
          rw [← Finset.sum_mul, mul_one_div]
        _ ≤ Real.sqrt (n.choose 2 : ℕ) * ‖Y‖ / ε :=
          div_le_div_of_nonneg_right hcs hε.le

end CoreTheorems

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- The standard orthonormal basis of `EuclideanSpace ℝ (Fin m)` has minimal height `1`. -/
theorem minHeight_euclideanSpace_basisFun (m : ℕ) :
    minHeight (EuclideanSpace.basisFun (Fin m) ℝ) = 1 :=
  minHeight_eq_one_of_orthonormal (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal

/-- Any repeated pair `![v, v]` is linearly dependent and hence has minimal height `0`. -/
theorem minHeight_repeated_fin_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) : minHeight ![v, v] = 0 := by
  refine minHeight_eq_zero_of_not_linearIndependent ?_
  intro hli
  have heq : (![v, v] : Fin 2 → E) 0 = ![v, v] 1 := rfl
  exact absurd (hli.injective heq) (by decide)

/-- Sharpness witness for `abs_coord_le_norm_div_minHeight`: for the orthogonal pair
`a := ![e 0, δ • e 1]` in `EuclideanSpace ℝ (Fin 2)` with `0 < δ ≤ 1`, one has `minHeight a = δ`,
and expanding `w := e 1` in `span (range a)` attains equality `|c 1| = ‖w‖ / minHeight a` in the
coordinate bound. -/
theorem abs_coord_le_norm_div_minHeight_sharp {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e 0, δ • e 1]
    minHeight a = δ ∧
      ∃! c : Fin 2 → ℝ, e 1 = ∑ j, c j • a j ∧ |c 1| = ‖e 1‖ / minHeight a := by
  intro e a
  have ha_orth : ⟪a 0, a 1⟫ = 0 := by
    simp [a, inner_smul_right, e.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have ha0 : ‖a 0‖ = 1 := e.norm_eq_one 0
  have ha1 : ‖a 1‖ = δ := by
    simp [a, norm_smul, e.norm_eq_one 1, abs_of_pos hδ]
  have hd0 :
      Metric.infDist (a 0) (Submodule.span ℝ (Set.range (a ∘ (0 : Fin 2).succAbove)) :
        Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [infDist_span_range_eq_norm_of_forall_inner_eq_zero (a 0) (a ∘ (0 : Fin 2).succAbove)
      (fun i ↦ by fin_cases i; exact ha_orth), ha0]
  have hd1 :
      Metric.infDist (a 1) (Submodule.span ℝ (Set.range (a ∘ (1 : Fin 2).succAbove)) :
        Set (EuclideanSpace ℝ (Fin 2))) = δ := by
    rw [infDist_span_range_eq_norm_of_forall_inner_eq_zero (a 1) (a ∘ (1 : Fin 2).succAbove)
      (fun i ↦ by fin_cases i; rw [real_inner_comm]; exact ha_orth), ha1]
  have hmh : minHeight a = δ := by
    have hmin_le : minHeight a ≤ δ := (minHeight_le_infDist a 1).trans hd1.le
    have hle_min : δ ≤ minHeight a := by
      rw [le_minHeight_iff]
      intro j
      fin_cases j
      · exact hδ1.trans hd0.ge
      · exact hd1.ge
    exact le_antisymm hmin_le hle_min
  refine ⟨hmh, ![0, δ⁻¹], ⟨?_, ?_⟩, fun c' ⟨hc', _⟩ ↦ ?_⟩
  · simp [a, Fin.sum_univ_two, smul_smul, inv_mul_cancel₀ hδ.ne']
  · rw [hmh, e.norm_eq_one 1, one_div, Matrix.cons_val_one, Matrix.cons_val_zero,
      abs_of_pos (inv_pos.mpr hδ)]
  · have hli : LinearIndependent ℝ a :=
      (minHeight_pos_iff_linearIndependent a).mp (hmh ▸ hδ)
    have hdiff : ∑ j : Fin 2, (c' j - ![0, δ⁻¹] j) • a j = 0 := by
      have heq : ∑ j : Fin 2, ![0, δ⁻¹] j • a j = e 1 := by
        simp [a, Fin.sum_univ_two, smul_smul, inv_mul_cancel₀ hδ.ne']
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc', heq, sub_self]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff j)

/-- Non-vacuity witness for `exists_tuple_minHeight_ge_of_not_subset_thickening`: the compact
unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` admits a pair with `minHeight ≥ 1`. -/
theorem exists_tuple_minHeight_ge_unitSphere :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, x i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧ 1 ≤ minHeight x := by
  refine exists_tuple_minHeight_ge_of_not_subset_thickening (m := 1)
    (by rw [finrank_euclideanSpace_fin]; decide) (isCompact_sphere _ _) zero_lt_one
    fun P hPrank ↦ ?_
  have hP_orth_pos : 0 < Module.finrank ℝ Pᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal P
    rw [hPrank, finrank_euclideanSpace_fin] at h
    omega
  have hne : Pᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hP_orth_pos
    exact lt_irrefl 0 hP_orth_pos
  obtain ⟨v, hvP, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hvne
  have huP : u ∈ Pᗮ := Pᗮ.smul_mem _ hvP
  refine ⟨u, by simp [hu_norm], ?_⟩
  rw [infDist_submodule_eq_norm_sub_starProjection P u, P.starProjection_apply_eq_zero_iff.mpr huP,
    sub_zero, hu_norm]

end Witnesses

end InnerProductSpace
