module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Univariate Cox–de Boor B-Splines, Rational NURBS, and Isoparametric Galerkin Spaces

This module develops the algebraic and geometric foundations of univariate Cox–de Boor B-spline
bases, tensor-product multivariate splines, rational NURBS parametrizations, and isoparametric
Galerkin approximation spaces:

1. **Univariate and tensor-product B-splines (`BSpline`)**: recursive Cox–de Boor basis functions
   with zero-denominator guards, compact half-open support containment on monotone knot sequences,
   global nonnegativity, upper bound by `1`, partition of unity on `[k p, k (n + 1))`,
   right-endpoint clamped extension `BSpline.clampedBasis` on `[k p, k (n + 1)]`, clamped uniform
   knot sequences `BSpline.clampedUniformKnot`, a concrete cubic uniform B-spline witness, and
   bivariate/multivariate tensor-product spline bases (`BSpline.tensorBasis`,
   `BSpline.piTensorBasis`).
2. **Rational NURBS (`NURBS`)**: weight sums, rational NURBS basis functions, vector-valued NURBS
   points on arbitrary real modules, nonnegativity, partition of unity (under positive or nonzero
   weight sums), recovery of unweighted B-splines under constant nonzero weights, convex-hull
   containment, componentwise box bounds in ordered modules and Euclidean spaces, and linear/affine
   equivariance.
3. **Isoparametric Galerkin spaces (`Isoparametric`)**: pushforward bases along an equivalence
   `F : Ω_hat ≃ Ω`, reference and physical Galerkin subspaces, explicit pullback linear isomorphism
   `Isoparametric.pullbackEquiv`, finite-dimensionality and dimension preservation, and containment
   of NURBS geometry coordinate functions (`Isoparametric.coord_mem_space`,
   `Isoparametric.euclideanCoord_mem_space`), together with non-vacuity and sharpness witnesses.

## Main declarations

* `BSpline.basis`, `BSpline.mem_Ico_of_basis_ne_zero`, `BSpline.basis_nonneg`,
  `BSpline.sum_basis_le_one`, `BSpline.basis_le_one`, `BSpline.sum_basis_eq_one`
* `BSpline.clampedBasis`, `BSpline.clampedUniformKnot`, `BSpline.sum_clampedBasis_eq_one`,
  `BSpline.exists_cubic_bspline_witness`
* `BSpline.tensorBasis`, `BSpline.sum_tensorBasis_eq_one`, `BSpline.piTensorBasis`,
  `BSpline.sum_piTensorBasis_eq_one`
* `BSpline.exists_bspline_basis_pos`, `BSpline.exists_bspline_basis_not_partition`
* `NURBS.weightSum`, `NURBS.basis`, `NURBS.point`, `NURBS.sum_basis_eq_one`,
  `NURBS.basis_const_eq`, `NURBS.point_mem_convexHull`, `NURBS.le_point_of_le`,
  `NURBS.point_le_of_le`, `NURBS.le_point_euclidean_of_le`, `NURBS.point_euclidean_le_of_le`,
  `NURBS.map_point`, `NURBS.affineMap_point`
* `NURBS.exists_nurbs_partition_witness`, `NURBS.exists_not_nurbs_pos_of_neg_weight`
* `Isoparametric.pushforward`, `Isoparametric.refSpace`, `Isoparametric.space`,
  `Isoparametric.pullbackEquiv`, `Isoparametric.finite_space`, `Isoparametric.coord_mem_space`,
  `Isoparametric.euclideanCoord_mem_space`, `Isoparametric.exists_isoparametric_coord_witness`
-/

@[expose] public section

/-! ### 1. Univariate and Tensor-Product Cox–de Boor B-Splines -/

namespace BSpline

/-- Univariate Cox–de Boor B-spline basis function $N_{i,p}(x)$ of degree `p : ℕ` at index `i : ℕ`
over a knot sequence `k : ℕ → ℝ`, guarded against zero denominators on repeated knots. -/
noncomputable def basis (k : ℕ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x => if k i ≤ x ∧ x < k (i + 1) then 1 else 0
  | p + 1, i, x =>
      (if k (i + p + 1) = k i then 0 else ((x - k i) / (k (i + p + 1) - k i)) * basis k p i x) +
      (if k (i + p + 2) = k (i + 1) then 0 else
        ((k (i + p + 2) - x) / (k (i + p + 2) - k (i + 1))) * basis k p (i + 1) x)

/-- Definitional formula for degree-`0` Cox–de Boor B-splines. -/
theorem basis_zero_def (k : ℕ → ℝ) (i : ℕ) :
    basis k 0 i = fun x ↦ if k i ≤ x ∧ x < k (i + 1) then 1 else 0 := rfl

/-- Pointwise evaluation of a degree-`0` Cox–de Boor B-spline. -/
@[simp, grind =]
theorem basis_zero_apply (k : ℕ → ℝ) (i : ℕ) (x : ℝ) :
    basis k 0 i x = if k i ≤ x ∧ x < k (i + 1) then 1 else 0 := rfl

/-- Cox–de Boor recurrence relation at degree `p + 1`. -/
theorem basis_succ_apply (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) :
    basis k (p + 1) i x =
      (if k (i + p + 1) = k i then 0 else ((x - k i) / (k (i + p + 1) - k i)) * basis k p i x) +
      (if k (i + p + 2) = k (i + 1) then 0 else
        ((k (i + p + 2) - x) / (k (i + p + 2) - k (i + 1))) * basis k p (i + 1) x) := rfl

private noncomputable def leftCoeff (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) : ℝ :=
  if k (i + p + 1) = k i then 0 else (x - k i) / (k (i + p + 1) - k i)

private noncomputable def rightCoeff (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) : ℝ :=
  if k (i + p + 1) = k i then 0 else (k (i + p + 1) - x) / (k (i + p + 1) - k i)

private theorem basis_succ_eq_coeff (k : ℕ → ℝ) (p i : ℕ) (x : ℝ) :
    basis k (p + 1) i x =
      leftCoeff k p i x * basis k p i x + rightCoeff k p (i + 1) x * basis k p (i + 1) x := by
  rw [basis_succ_apply]
  congr 1
  · simp [leftCoeff]
  · simp [rightCoeff, Nat.add_assoc, Nat.add_left_comm]

/-- Support containment on a monotone knot sequence: `basis k p i x ≠ 0` implies
`x ∈ Set.Ico (k i) (k (i + p + 1))`. -/
theorem mem_Ico_of_basis_ne_zero {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ}
    (hx : basis k p i x ≠ 0) : x ∈ Set.Ico (k i) (k (i + p + 1)) := by
  induction p generalizing i with
  | zero =>
    rw [basis_zero_apply] at hx
    split_ifs at hx with h
    · exact h
    · exact False.elim (hx rfl)
  | succ p ih =>
    rw [basis_succ_apply] at hx
    by_cases h1 :
        (if k (i + p + 1) = k i then 0 else
          ((x - k i) / (k (i + p + 1) - k i)) * basis k p i x) = 0
    · rw [h1, zero_add] at hx
      have hb : basis k p (i + 1) x ≠ 0 := by
        intro hzero; apply hx; split_ifs <;> simp [hzero]
      have hmem := ih hb
      refine ⟨(hk (Nat.le_succ i)).trans hmem.1, ?_⟩
      simpa [Nat.add_assoc, Nat.add_left_comm] using hmem.2
    · have hb : basis k p i x ≠ 0 := by
        intro hzero; apply h1; split_ifs <;> simp [hzero]
      have hmem := ih hb
      exact ⟨hmem.1, lt_of_lt_of_le hmem.2 (hk (by omega))⟩

/-- Vanishing of `BSpline.basis k p i x` for `x < k i` on a monotone knot sequence. -/
theorem basis_eq_zero_of_lt {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ} (hx : x < k i) :
    basis k p i x = 0 := by
  by_contra hne
  exact absurd (mem_Ico_of_basis_ne_zero hk hne).1 (not_le_of_gt hx)

/-- Vanishing of `BSpline.basis k p i x` for `k (i + p + 1) ≤ x` on a monotone knot sequence. -/
theorem basis_eq_zero_of_le {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ}
    (hx : k (i + p + 1) ≤ x) : basis k p i x = 0 := by
  by_contra hne
  exact absurd (mem_Ico_of_basis_ne_zero hk hne).2 (not_lt_of_ge hx)

/-- Vanishing of `BSpline.basis k p i x` outside `Set.Ico (k i) (k (i + p + 1))`. -/
theorem basis_eq_zero_of_notMem {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ} {x : ℝ}
    (hx : x ∉ Set.Ico (k i) (k (i + p + 1))) : basis k p i x = 0 := by
  by_contra hne
  exact hx (mem_Ico_of_basis_ne_zero hk hne)

/-- Vanishing of `BSpline.basis k p i x` when `k i = k (i + p + 1)` on a monotone knot sequence. -/
theorem basis_eq_zero_of_eq {k : ℕ → ℝ} (hk : Monotone k) {p i : ℕ}
    (heq : k i = k (i + p + 1)) (x : ℝ) : basis k p i x = 0 :=
  basis_eq_zero_of_notMem hk (by simp [heq])

/-- Global nonnegativity of Cox–de Boor B-splines on any monotone knot sequence. -/
theorem basis_nonneg {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) (x : ℝ) : 0 ≤ basis k p i x := by
  induction p generalizing i with
  | zero =>
    rw [basis_zero_apply]
    split_ifs <;> norm_num
  | succ p ih =>
    rw [basis_succ_apply]
    refine add_nonneg ?_ ?_
    · split_ifs with heq
      · exact le_rfl
      · by_cases hx : x < k i
        · simp [basis_eq_zero_of_lt hk hx]
        · have hlt : k i < k (i + p + 1) := lt_of_le_of_ne (hk (by omega)) (Ne.symm heq)
          exact mul_nonneg (div_nonneg (sub_nonneg.mpr (not_lt.mp hx)) (sub_pos.mpr hlt).le)
            (ih i)
    · split_ifs with heq
      · exact le_rfl
      · by_cases hx : k (i + p + 2) ≤ x
        · have hzero : basis k p (i + 1) x = 0 :=
            basis_eq_zero_of_le hk (by simpa [Nat.add_assoc, Nat.add_left_comm] using hx)
          simp [hzero]
        · have hlt_k : k (i + 1) < k (i + p + 2) := lt_of_le_of_ne (hk (by omega)) (Ne.symm heq)
          exact mul_nonneg (div_nonneg (sub_nonneg.mpr (not_le.mp hx).le) (sub_pos.mpr hlt_k).le)
            (ih (i + 1))

private theorem leftCoeff_add_rightCoeff_mul_basis {k : ℕ → ℝ} (hk : Monotone k)
    (p j : ℕ) (x : ℝ) :
    (leftCoeff k p j x + rightCoeff k p j x) * basis k p j x = basis k p j x := by
  by_cases heq : k (j + p + 1) = k j
  · simp [basis_eq_zero_of_eq hk heq.symm x]
  · have hsum : leftCoeff k p j x + rightCoeff k p j x = 1 := by
      simp only [leftCoeff, rightCoeff, heq, ↓reduceIte]
      have hsub : k (j + p + 1) - k j ≠ 0 := sub_ne_zero.mpr heq
      field_simp
      ring
    rw [hsum, one_mul]

private theorem sum_basis_succ_identity {k : ℕ → ℝ} (hk : Monotone k) (m p : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (m + 1), basis k (p + 1) i x =
      leftCoeff k p 0 x * basis k p 0 x +
        (∑ j ∈ Finset.range m, basis k p (j + 1) x) +
        rightCoeff k p (m + 1) x * basis k p (m + 1) x := by
  simp_rw [basis_succ_eq_coeff]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ]
  have hmid :
      (∑ j ∈ Finset.range m, leftCoeff k p (j + 1) x * basis k p (j + 1) x) +
        (∑ j ∈ Finset.range m, rightCoeff k p (j + 1) x * basis k p (j + 1) x) =
      ∑ j ∈ Finset.range m, basis k p (j + 1) x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_mul, leftCoeff_add_rightCoeff_mul_basis hk p (j + 1) x]
  linarith

private theorem leftCoeff_mul_basis_le {k : ℕ → ℝ} (hk : Monotone k) (p j : ℕ) (x : ℝ) :
    leftCoeff k p j x * basis k p j x ≤ basis k p j x := by
  by_cases hzero : basis k p j x = 0
  · simp [hzero]
  · have hmem := mem_Ico_of_basis_ne_zero hk hzero
    have heq : k (j + p + 1) ≠ k j := (ne_of_lt (hmem.1.trans_lt hmem.2)).symm
    have hcoeff : leftCoeff k p j x ≤ 1 := by
      simp only [leftCoeff, heq, ↓reduceIte]
      exact (div_le_one (sub_pos.mpr (hmem.1.trans_lt hmem.2))).mpr (sub_le_sub_right hmem.2.le _)
    exact mul_le_of_le_one_left (basis_nonneg hk p j x) hcoeff

private theorem rightCoeff_mul_basis_le {k : ℕ → ℝ} (hk : Monotone k) (p j : ℕ) (x : ℝ) :
    rightCoeff k p j x * basis k p j x ≤ basis k p j x := by
  by_cases hzero : basis k p j x = 0
  · simp [hzero]
  · have hmem := mem_Ico_of_basis_ne_zero hk hzero
    have heq : k (j + p + 1) ≠ k j := (ne_of_lt (hmem.1.trans_lt hmem.2)).symm
    have hcoeff : rightCoeff k p j x ≤ 1 := by
      simp only [rightCoeff, heq, ↓reduceIte]
      exact (div_le_one (sub_pos.mpr (hmem.1.trans_lt hmem.2))).mpr (sub_le_sub_left hmem.1 _)
    exact mul_le_of_le_one_left (basis_nonneg hk p j x) hcoeff

/-- On any monotone knot sequence, every partial sum of Cox–de Boor B-splines is at most `1`
everywhere on `ℝ`. -/
theorem sum_basis_le_one {k : ℕ → ℝ} (hk : Monotone k) (m p : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range m, basis k p i x ≤ 1 := by
  induction p generalizing m with
  | zero =>
    by_cases hEx : ∃ i ∈ Finset.range m, basis k 0 i x ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hEx
      have hi₀_mem : x ∈ Set.Ico (k i₀) (k (i₀ + 1)) := by
        simpa using mem_Ico_of_basis_ne_zero hk hne
      have hsum : ∑ i ∈ Finset.range m, basis k 0 i x = basis k 0 i₀ x := by
        refine Finset.sum_eq_single i₀ (fun j _ hj ↦ ?_) (fun hnot ↦ absurd hi₀ hnot)
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact basis_eq_zero_of_le hk ((hk hlt).trans hi₀_mem.1)
        · exact basis_eq_zero_of_lt hk (hi₀_mem.2.trans_le (hk hgt))
      rw [hsum, basis_zero_apply]
      split_ifs <;> norm_num
    · push Not at hEx
      rw [Finset.sum_eq_zero hEx]
      exact zero_le_one
  | succ p ih =>
    cases m with
    | zero => simp
    | succ m =>
      calc
        ∑ i ∈ Finset.range (m + 1), basis k (p + 1) i x
            = leftCoeff k p 0 x * basis k p 0 x +
                (∑ j ∈ Finset.range m, basis k p (j + 1) x) +
                rightCoeff k p (m + 1) x * basis k p (m + 1) x :=
              sum_basis_succ_identity hk m p x
        _ ≤ basis k p 0 x + (∑ j ∈ Finset.range m, basis k p (j + 1) x) +
              basis k p (m + 1) x := by
              gcongr
              · exact leftCoeff_mul_basis_le hk p 0 x
              · exact rightCoeff_mul_basis_le hk p (m + 1) x
        _ = ∑ j ∈ Finset.range (m + 2), basis k p j x := by
              rw [Finset.sum_range_succ, Finset.sum_range_succ']
              ring
        _ ≤ 1 := ih (m + 2)

/-- Every Cox–de Boor B-spline on a monotone knot sequence is bounded above by `1` on `ℝ`. -/
theorem basis_le_one {k : ℕ → ℝ} (hk : Monotone k) (p i : ℕ) (x : ℝ) : basis k p i x ≤ 1 := by
  have hle : basis k p i x ≤ ∑ j ∈ Finset.range (i + 1), basis k p j x :=
    Finset.single_le_sum (fun j _ ↦ basis_nonneg hk p j x)
      (Finset.mem_range.mpr (Nat.lt_succ_self i))
  exact hle.trans (sum_basis_le_one hk (i + 1) p x)

/-- **Partition of unity for Cox–de Boor B-splines**: if `Monotone k`, `p ≤ n`, and
`x ∈ Set.Ico (k p) (k (n + 1))`, then `∑ i ∈ Finset.range (n + 1), basis k p i x = 1`. -/
theorem sum_basis_eq_one {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (k p) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), basis k p i x = 1 := by
  induction p with
  | zero =>
    let S : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ x < k (i + 1)
    have hS : S.Nonempty := ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), hx.2⟩⟩
    let i₀ : ℕ := S.min' hS
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS
    have hi₀_range : i₀ ∈ Finset.range (n + 1) := (Finset.mem_filter.mp hi₀_mem).1
    have hi₀_lt : x < k (i₀ + 1) := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_le : k i₀ ≤ x := by
      cases hi₀_eq : i₀ with
      | zero => exact hx.1
      | succ j =>
        have hj_range : j ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (lt_trans (by omega) (Finset.mem_range.mp hi₀_range))
        have hj_not : j ∉ S := fun hjS ↦
          Nat.not_lt_of_ge (Finset.min'_le S j hjS) (by omega : j < i₀)
        rw [Finset.mem_filter] at hj_not
        push Not at hj_not
        exact hj_not hj_range
    have hsum : ∑ i ∈ Finset.range (n + 1), basis k 0 i x = basis k 0 i₀ x := by
      refine Finset.sum_eq_single i₀ (fun j hj_range hj_ne ↦ ?_)
        (fun hnot ↦ absurd hi₀_range hnot)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hj_not : j ∉ S := fun hjS ↦ Nat.not_lt_of_ge (Finset.min'_le S j hjS) hlt
        rw [Finset.mem_filter] at hj_not
        push Not at hj_not
        exact basis_eq_zero_of_le hk (hj_not hj_range)
      · exact basis_eq_zero_of_lt hk (hi₀_lt.trans_le (hk hgt))
    rw [hsum, basis_zero_apply]
    split_ifs with h
    · rfl
    · exact absurd ⟨hi₀_le, hi₀_lt⟩ h
  | succ p ih =>
    have h0 : basis k p 0 x = 0 := basis_eq_zero_of_le hk (by simpa using hx.1)
    have hn1 : basis k p (n + 1) x = 0 := basis_eq_zero_of_lt hk hx.2
    rw [sum_basis_succ_identity hk n p x, h0, mul_zero, zero_add, hn1, mul_zero, add_zero]
    have hih := ih (Nat.le_of_succ_le hpn) ⟨(hk (Nat.le_succ p)).trans hx.1, hx.2⟩
    rw [Finset.sum_range_succ', h0, add_zero] at hih
    exact hih

/-- `Fin (n + 1)` version of the Cox–de Boor partition of unity on `Set.Ico (k p) (k (n + 1))`. -/
theorem sum_basis_fin_eq_one {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico (k p) (k (n + 1))) : ∑ i : Fin (n + 1), basis k p i x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ basis k p i x) (n + 1)]
  exact sum_basis_eq_one hk hpn hx

/-- Exact power formula for the final basis function `BSpline.basis k q n x` on the last span
`Set.Ico (k n) (k (n + 1))` when knots `n + 1` through `n + q + 1` are clamped at `k (n + 1)`. -/
theorem basis_last_eq_pow_on_Ico {k : ℕ → ℝ} (hk : Monotone k) {q n : ℕ}
    (hk_lt : k n < k (n + 1)) (hk_clamp : ∀ j, n + 1 ≤ j → j ≤ n + q + 1 → k j = k (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ico (k n) (k (n + 1))) :
    basis k q n x = ((x - k n) / (k (n + 1) - k n)) ^ q := by
  induction q with
  | zero => simp [hx.1, hx.2]
  | succ q ih =>
    have hk_clamp_q : ∀ j, n + 1 ≤ j → j ≤ n + q + 1 → k j = k (n + 1) :=
      fun j hj1 hj2 ↦ hk_clamp j hj1 (Nat.le_succ_of_le hj2)
    have hq_eq : k (n + q + 1) = k (n + 1) := hk_clamp (n + q + 1) (by omega) (by omega)
    have hne : k (n + q + 1) ≠ k n := by rw [hq_eq]; exact ne_of_gt hk_lt
    have hright : basis k q (n + 1) x = 0 := basis_eq_zero_of_lt hk hx.2
    rw [basis_succ_apply, hright, mul_zero, ite_self, add_zero, ite_eq_right hne, hq_eq,
      ih hk_clamp_q, pow_succ']

/-- Right-endpoint clamped extension of `BSpline.basis`: agrees with `BSpline.basis k p i x` on
`x < k (n + 1)` and equals `if i = n then 1 else 0` at `x = k (n + 1)` when `k p < k (n + 1)`. -/
noncomputable def clampedBasis (k : ℕ → ℝ) (p n i : ℕ) (x : ℝ) : ℝ :=
  if x = k (n + 1) ∧ k p < k (n + 1) then (if i = n then 1 else 0) else basis k p i x

/-- Definitional formula for `BSpline.clampedBasis`. -/
theorem clampedBasis_def (k : ℕ → ℝ) (p n i : ℕ) (x : ℝ) :
    clampedBasis k p n i x =
      if x = k (n + 1) ∧ k p < k (n + 1) then (if i = n then 1 else 0) else basis k p i x := rfl

/-- Away from `k (n + 1)`, `BSpline.clampedBasis` agrees with `BSpline.basis`. -/
theorem clampedBasis_eq_basis_of_ne (k : ℕ → ℝ) (p n i : ℕ) {x : ℝ} (hx : x ≠ k (n + 1)) :
    clampedBasis k p n i x = basis k p i x := by simp [clampedBasis, hx]

/-- On `x < k (n + 1)`, `BSpline.clampedBasis` agrees with `BSpline.basis`. -/
theorem clampedBasis_eq_basis_of_lt (k : ℕ → ℝ) (p n i : ℕ) {x : ℝ} (hx : x < k (n + 1)) :
    clampedBasis k p n i x = basis k p i x := clampedBasis_eq_basis_of_ne k p n i (ne_of_lt hx)

/-- At a nondegenerate right endpoint `x = k (n + 1)` (`k p < k (n + 1)`),
`BSpline.clampedBasis` acts as the Kronecker delta at `n`. -/
@[simp]
theorem clampedBasis_right {k : ℕ → ℝ} {p n : ℕ} (hk_lt : k p < k (n + 1)) (i : ℕ) :
    clampedBasis k p n i (k (n + 1)) = if i = n then 1 else 0 := by simp [clampedBasis, hk_lt]

/-- Global nonnegativity of `BSpline.clampedBasis` on any monotone knot sequence. -/
theorem clampedBasis_nonneg {k : ℕ → ℝ} (hk : Monotone k) (p n i : ℕ) (x : ℝ) :
    0 ≤ clampedBasis k p n i x := by
  rw [clampedBasis]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact basis_nonneg hk p i x

/-- Global upper bound `≤ 1` for `BSpline.clampedBasis` on any monotone knot sequence. -/
theorem clampedBasis_le_one {k : ℕ → ℝ} (hk : Monotone k) (p n i : ℕ) (x : ℝ) :
    clampedBasis k p n i x ≤ 1 := by
  rw [clampedBasis]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact basis_le_one hk p i x

/-- Closed-interval partition of unity for `BSpline.clampedBasis` on `Set.Icc (k p) (k (n + 1))`
when `Monotone k`, `p ≤ n`, and `k p < k (n + 1)`. -/
theorem sum_clampedBasis_eq_one {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hk_lt : k p < k (n + 1)) {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) :
    ∑ i ∈ Finset.range (n + 1), clampedBasis k p n i x = 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp [hk_lt, Finset.mem_range.mpr (Nat.lt_succ_self n)]
  · have heq : ∀ i ∈ Finset.range (n + 1), clampedBasis k p n i x = basis k p i x :=
      fun i _ ↦ clampedBasis_eq_basis_of_lt k p n i hx_lt
    rw [Finset.sum_congr rfl heq]
    exact sum_basis_eq_one hk hpn ⟨hx.1, hx_lt⟩

/-- `Fin (n + 1)` version of the closed-interval partition of unity for `BSpline.clampedBasis`. -/
theorem sum_clampedBasis_fin_eq_one {k : ℕ → ℝ} (hk : Monotone k) {p n : ℕ} (hpn : p ≤ n)
    (hk_lt : k p < k (n + 1)) {x : ℝ} (hx : x ∈ Set.Icc (k p) (k (n + 1))) :
    ∑ i : Fin (n + 1), clampedBasis k p n i x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ clampedBasis k p n i x) (n + 1)]
  exact sum_clampedBasis_eq_one hk hpn hk_lt hx

/-- Clamped uniform knot sequence on `[a, b]` for `n + 1` basis functions of degree `p`: repeats
`a` for `j ≤ p`, steps uniformly through `(n - p + 1)` subintervals on `p < j < n + 1`, and
clamps at `b` for `n + 1 ≤ j`. -/
noncomputable def clampedUniformKnot (n p : ℕ) (a b : ℝ) (j : ℕ) : ℝ :=
  if j ≤ p then a
  else if n + 1 ≤ j then b
  else a + ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a)

/-- Definitional formula for `BSpline.clampedUniformKnot`. -/
theorem clampedUniformKnot_def (n p : ℕ) (a b : ℝ) (j : ℕ) :
    clampedUniformKnot n p a b j =
      if j ≤ p then a
      else if n + 1 ≤ j then b
      else a + ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) := rfl

/-- Lower clamping identity `BSpline.clampedUniformKnot n p a b j = a` for `j ≤ p`. -/
@[simp]
theorem clampedUniformKnot_of_le (n p : ℕ) (a b : ℝ) {j : ℕ} (hj : j ≤ p) :
    clampedUniformKnot n p a b j = a := by simp [clampedUniformKnot, hj]

/-- Upper clamping identity `BSpline.clampedUniformKnot n p a b j = b` for `p ≤ n` and
`n + 1 ≤ j`. -/
@[simp]
theorem clampedUniformKnot_of_ge {n p : ℕ} (hpn : p ≤ n) (a b : ℝ) {j : ℕ} (hj : n + 1 ≤ j) :
    clampedUniformKnot n p a b j = b := by
  have hj_gt : ¬ j ≤ p := by omega
  simp [clampedUniformKnot, hj_gt, hj]

/-- Monotonicity of `BSpline.clampedUniformKnot n p a b` whenever `a ≤ b`. -/
theorem monotone_clampedUniformKnot (n p : ℕ) {a b : ℝ} (hab : a ≤ b) :
    Monotone (clampedUniformKnot n p a b) := by
  intro i j hij
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hden_pos : (0 : ℝ) < ((n - p + 1 : ℕ) : ℝ) := by positivity
  simp only [clampedUniformKnot]
  split_ifs with hi1 hj1 hj2 hi2 hj2
  · exact le_rfl
  · exact hab
  · have hmul : 0 ≤ ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) := by positivity
    linarith
  · omega
  · exact le_rfl
  · omega
  · omega
  · have hle_num : ((i - p : ℕ) : ℝ) ≤ ((n - p + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : i - p ≤ n - p + 1)
    have hmul : ((i - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) ≤ b - a :=
      mul_le_of_le_one_left hba ((div_le_one hden_pos).mpr hle_num)
    linarith
  · have hle_num : ((i - p : ℕ) : ℝ) ≤ ((j - p : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hij p
    gcongr

/-- Every value of `BSpline.clampedUniformKnot n p a b` lies in `Set.Icc a b` when `a ≤ b`. -/
theorem clampedUniformKnot_mem_Icc (n p : ℕ) {a b : ℝ} (hab : a ≤ b) (j : ℕ) :
    clampedUniformKnot n p a b j ∈ Set.Icc a b := by
  have hm := monotone_clampedUniformKnot n p hab
  refine ⟨?_, ?_⟩
  · simpa [clampedUniformKnot_of_le n p a b (Nat.zero_le p)] using hm (Nat.zero_le j)
  · simp only [clampedUniformKnot]
    split_ifs with h1 h2
    · exact hab
    · exact le_rfl
    · have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hden_pos : (0 : ℝ) < ((n - p + 1 : ℕ) : ℝ) := by positivity
      have hle_num : ((j - p : ℕ) : ℝ) ≤ ((n - p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j - p ≤ n - p + 1)
      have hmul : ((j - p : ℕ) : ℝ) / ((n - p + 1 : ℕ) : ℝ) * (b - a) ≤ b - a :=
        mul_le_of_le_one_left hba ((div_le_one hden_pos).mpr hle_num)
      linarith

/-- Closed-interval partition of unity for `BSpline.clampedBasis` on
`BSpline.clampedUniformKnot n p a b` whenever `p ≤ n` and `a < b`. -/
theorem sum_clampedBasis_clampedUniformKnot_eq_one {n p : ℕ} (hpn : p ≤ n) {a b : ℝ}
    (hab : a < b) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i : Fin (n + 1), clampedBasis (clampedUniformKnot n p a b) p n i x = 1 := by
  have hk_mono := monotone_clampedUniformKnot n p hab.le
  have hkp : clampedUniformKnot n p a b p = a := clampedUniformKnot_of_le n p a b le_rfl
  have hkn : clampedUniformKnot n p a b (n + 1) = b := clampedUniformKnot_of_ge hpn a b le_rfl
  exact sum_clampedBasis_fin_eq_one hk_mono hpn (by simpa [hkp, hkn] using hab)
    (by simpa [hkp, hkn] using hx)

/-- **Cubic uniform B-spline witness**: on `[0, 1]` with `n = 4`, degree `p = 3`, and clamped
uniform knots `(0, 0, 0, 0, 1/2, 1, 1, 1, 1)`, the clamped basis is nonnegative and sums to `1` on
`[0, 1]` (tested at `1/4`, `1/2`, and `1`), with `clampedBasis k 3 4 0 (1 / 4) = 1 / 8 > 0`. -/
theorem exists_cubic_bspline_witness :
    let k := clampedUniformKnot 4 3 0 1
    Monotone k ∧ k 3 = 0 ∧ k 4 = 1 / 2 ∧ k 5 = 1 ∧
      (∀ (i : Fin 5) (x : ℝ), 0 ≤ clampedBasis k 3 4 i x ∧ clampedBasis k 3 4 i x ≤ 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin 5, clampedBasis k 3 4 i x = 1) ∧
      (∑ i : Fin 5, clampedBasis k 3 4 i (1 / 4) = 1) ∧
      (∑ i : Fin 5, clampedBasis k 3 4 i (1 / 2) = 1) ∧
      (∑ i : Fin 5, clampedBasis k 3 4 i 1 = 1) ∧
      0 < clampedBasis k 3 4 0 (1 / 4) := by
  intro k
  have hk_mono : Monotone k := monotone_clampedUniformKnot 4 3 zero_le_one
  have hk0 : k 0 = 0 := clampedUniformKnot_of_le 4 3 0 1 (by decide)
  have hk1 : k 1 = 0 := clampedUniformKnot_of_le 4 3 0 1 (by decide)
  have hk2 : k 2 = 0 := clampedUniformKnot_of_le 4 3 0 1 (by decide)
  have hk3 : k 3 = 0 := clampedUniformKnot_of_le 4 3 0 1 (by decide)
  have hk4 : k 4 = 1 / 2 := by norm_num [k, clampedUniformKnot]
  have hk5 : k 5 = 1 := clampedUniformKnot_of_ge (by decide) 0 1 le_rfl
  have hsum_all : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin 5, clampedBasis k 3 4 i x = 1 :=
    fun x hx ↦ sum_clampedBasis_clampedUniformKnot_eq_one (by decide) zero_lt_one hx
  have hpos_quarter : 0 < clampedBasis k 3 4 0 (1 / 4) := by
    rw [clampedBasis_eq_basis_of_lt k 3 4 0 (by rw [hk5]; norm_num)]
    have hb0_3 : basis k 0 3 (1 / 4) = 1 := by
      rw [basis_zero_apply, hk3, hk4]
      split_ifs with h
      · rfl
      · exact absurd ⟨by norm_num, by norm_num⟩ h
    have hb0_0 : basis k 0 0 (1 / 4) = 0 := basis_eq_zero_of_eq hk_mono (by rw [hk0, hk1]) _
    have hb0_1 : basis k 0 1 (1 / 4) = 0 := basis_eq_zero_of_eq hk_mono (by rw [hk1, hk2]) _
    have hb0_2 : basis k 0 2 (1 / 4) = 0 := basis_eq_zero_of_eq hk_mono (by rw [hk2, hk3]) _
    have hb1_1 : basis k 1 1 (1 / 4) = 0 := by rw [basis_succ_apply, hb0_1, hb0_2]; simp
    have hb1_2 : basis k 1 2 (1 / 4) = 1 / 2 := by
      rw [basis_succ_apply, hb0_2, hb0_3, hk2, hk3, hk4]; norm_num
    have hb2_0 : basis k 2 0 (1 / 4) = 0 := by
      rw [basis_succ_apply, basis_succ_apply, hb0_0, hb0_1, hb1_1]; simp
    have hb2_1 : basis k 2 1 (1 / 4) = 1 / 4 := by
      rw [basis_succ_apply, hb1_1, hb1_2, hk1, hk2, hk4]; norm_num
    rw [basis_succ_apply, hb2_0, hb2_1, hk1, hk4]
    norm_num
  refine ⟨hk_mono, hk3, hk4, hk5, fun i x ↦ ⟨clampedBasis_nonneg hk_mono 3 4 i x,
      clampedBasis_le_one hk_mono 3 4 i x⟩, hsum_all,
    hsum_all (1 / 4) (by norm_num), hsum_all (1 / 2) (by norm_num), hsum_all 1 (by norm_num),
    hpos_quarter⟩

/-- Positive witness for `BSpline.basis` on a monotone knot sequence. -/
theorem exists_bspline_basis_pos :
    ∃ (k : ℕ → ℝ) (p i : ℕ) (x : ℝ), Monotone k ∧ 0 < basis k p i x := by
  refine ⟨clampedUniformKnot 4 3 0 1, 0, 3, 1 / 4,
    monotone_clampedUniformKnot 4 3 zero_le_one, ?_⟩
  have hk3 : clampedUniformKnot 4 3 0 1 3 = 0 := clampedUniformKnot_of_le 4 3 0 1 le_rfl
  have hk4 : clampedUniformKnot 4 3 0 1 4 = 1 / 2 := by norm_num [clampedUniformKnot]
  rw [basis_zero_apply, hk3, hk4]
  split_ifs with h
  · exact zero_lt_one
  · exact absurd ⟨by norm_num, by norm_num⟩ h

/-- Sharpness witness for `BSpline.sum_basis_eq_one`: the lower endpoint `k p` cannot be relaxed
to `k 0`, as shown by `k j = j`, `p = 1`, `n = 2`, `x = 1 / 2`. -/
theorem exists_bspline_basis_not_partition :
    ∃ (k : ℕ → ℝ) (p n : ℕ) (x : ℝ),
      StrictMono k ∧ p ≤ n ∧ x ∈ Set.Ico (k 0) (k (n + 1)) ∧
        ∑ i ∈ Finset.range (n + 1), basis k p i x ≠ 1 := by
  let k : ℕ → ℝ := fun j ↦ (j : ℝ)
  refine ⟨k, 1, 2, 1 / 2, fun _ _ h ↦ Nat.cast_lt.mpr h, by decide, ?_, ?_⟩
  · simp [k]; norm_num
  · have hsum : ∑ i ∈ Finset.range 3, basis k 1 i (1 / 2) = 1 / 2 := by
      simp [Finset.sum_range_succ, basis_succ_apply, k]
      norm_num
    rw [hsum]
    norm_num

/-! #### Tensor-Product B-Spline Bases -/

/-- Bivariate tensor-product basis on `Ω₁ × Ω₂` formed from univariate families `b₁` and `b₂`. -/
def tensorBasis {ι₁ ι₂ Ω₁ Ω₂ : Type*} (b₁ : ι₁ → Ω₁ → ℝ) (b₂ : ι₂ → Ω₂ → ℝ) :
    ι₁ × ι₂ → Ω₁ × Ω₂ → ℝ :=
  fun i x ↦ b₁ i.1 x.1 * b₂ i.2 x.2

/-- Definitional formula for `BSpline.tensorBasis`. -/
theorem tensorBasis_def {ι₁ ι₂ Ω₁ Ω₂ : Type*} (b₁ : ι₁ → Ω₁ → ℝ) (b₂ : ι₂ → Ω₂ → ℝ) :
    tensorBasis b₁ b₂ = fun i x ↦ b₁ i.1 x.1 * b₂ i.2 x.2 := rfl

/-- Pointwise evaluation of `BSpline.tensorBasis`. -/
@[simp, grind =]
theorem tensorBasis_apply {ι₁ ι₂ Ω₁ Ω₂ : Type*} (b₁ : ι₁ → Ω₁ → ℝ) (b₂ : ι₂ → Ω₂ → ℝ)
    (i : ι₁ × ι₂) (x : Ω₁ × Ω₂) : tensorBasis b₁ b₂ i x = b₁ i.1 x.1 * b₂ i.2 x.2 := rfl

/-- Nonnegativity of `BSpline.tensorBasis` from nonnegativity of the factor bases. -/
theorem tensorBasis_nonneg {ι₁ ι₂ Ω₁ Ω₂ : Type*} {b₁ : ι₁ → Ω₁ → ℝ} {b₂ : ι₂ → Ω₂ → ℝ}
    {x : Ω₁ × Ω₂} (h₁ : ∀ i₁, 0 ≤ b₁ i₁ x.1) (h₂ : ∀ i₂, 0 ≤ b₂ i₂ x.2) (i : ι₁ × ι₂) :
    0 ≤ tensorBasis b₁ b₂ i x :=
  mul_nonneg (h₁ i.1) (h₂ i.2)

/-- Upper bound `≤ 1` for `BSpline.tensorBasis` when `b₁ ≤ 1` and `0 ≤ b₂ ≤ 1`. -/
theorem tensorBasis_le_one {ι₁ ι₂ Ω₁ Ω₂ : Type*} {b₁ : ι₁ → Ω₁ → ℝ} {b₂ : ι₂ → Ω₂ → ℝ}
    {x : Ω₁ × Ω₂} (h₁_le : ∀ i₁, b₁ i₁ x.1 ≤ 1) (h₂_nonneg : ∀ i₂, 0 ≤ b₂ i₂ x.2)
    (h₂_le : ∀ i₂, b₂ i₂ x.2 ≤ 1) (i : ι₁ × ι₂) : tensorBasis b₁ b₂ i x ≤ 1 :=
  (mul_le_of_le_one_left (h₂_nonneg i.2) (h₁_le i.1)).trans (h₂_le i.2)

/-- Partition of unity for `BSpline.tensorBasis` over finite index types `ι₁ × ι₂`. -/
theorem sum_tensorBasis_eq_one {ι₁ ι₂ Ω₁ Ω₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {b₁ : ι₁ → Ω₁ → ℝ} {b₂ : ι₂ → Ω₂ → ℝ} {x : Ω₁ × Ω₂}
    (h₁ : ∑ i₁, b₁ i₁ x.1 = 1) (h₂ : ∑ i₂, b₂ i₂ x.2 = 1) :
    ∑ i : ι₁ × ι₂, tensorBasis b₁ b₂ i x = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [tensorBasis_apply, ← Finset.mul_sum, h₂, mul_one, h₁]

/-- Multivariate tensor-product basis over an arbitrary finite family of factor domains
`d ↦ Ω d` and index types `d ↦ ι d`. -/
def piTensorBasis {δ : Type*} [Fintype δ] {ι Ω : δ → Type*}
    (b : ∀ d, ι d → Ω d → ℝ) : (∀ d, ι d) → (∀ d, Ω d) → ℝ :=
  fun i x ↦ ∏ d, b d (i d) (x d)

/-- Definitional formula for `BSpline.piTensorBasis`. -/
theorem piTensorBasis_def {δ : Type*} [Fintype δ] {ι Ω : δ → Type*}
    (b : ∀ d, ι d → Ω d → ℝ) : piTensorBasis b = fun i x ↦ ∏ d, b d (i d) (x d) := rfl

/-- Pointwise evaluation of `BSpline.piTensorBasis`. -/
@[simp, grind =]
theorem piTensorBasis_apply {δ : Type*} [Fintype δ] {ι Ω : δ → Type*}
    (b : ∀ d, ι d → Ω d → ℝ) (i : ∀ d, ι d) (x : ∀ d, Ω d) :
    piTensorBasis b i x = ∏ d, b d (i d) (x d) := rfl

/-- Nonnegativity of `BSpline.piTensorBasis` from nonnegativity of each factor basis. -/
theorem piTensorBasis_nonneg {δ : Type*} [Fintype δ] {ι Ω : δ → Type*}
    {b : ∀ d, ι d → Ω d → ℝ} {x : ∀ d, Ω d} (h : ∀ d j, 0 ≤ b d j (x d)) (i : ∀ d, ι d) :
    0 ≤ piTensorBasis b i x :=
  Finset.prod_nonneg fun d _ ↦ h d (i d)

/-- Upper bound `≤ 1` for `BSpline.piTensorBasis` from `[0, 1]`-valued factor bases. -/
theorem piTensorBasis_le_one {δ : Type*} [Fintype δ] {ι Ω : δ → Type*}
    {b : ∀ d, ι d → Ω d → ℝ} {x : ∀ d, Ω d} (hnonneg : ∀ d j, 0 ≤ b d j (x d))
    (hle : ∀ d j, b d j (x d) ≤ 1) (i : ∀ d, ι d) : piTensorBasis b i x ≤ 1 :=
  Finset.prod_le_one₀ (fun d _ ↦ hnonneg d (i d)) (fun d _ ↦ hle d (i d))

/-- Partition of unity for `BSpline.piTensorBasis` over `∀ d, ι d`. -/
theorem sum_piTensorBasis_eq_one {δ : Type*} [Fintype δ] [DecidableEq δ] {ι Ω : δ → Type*}
    [∀ d, Fintype (ι d)] {b : ∀ d, ι d → Ω d → ℝ} {x : ∀ d, Ω d}
    (h : ∀ d, ∑ j : ι d, b d j (x d) = 1) : ∑ i : ∀ d, ι d, piTensorBasis b i x = 1 := by
  have hprod := Fintype.prod_sum (fun d j ↦ b d j (x d))
  simpa [piTensorBasis, h] using hprod.symm

end BSpline

/-! ### 2. Rational NURBS Bases, Convex Hull Bounds, and Equivariance -/

namespace NURBS

section Fintype

variable {ι : Type*} [Fintype ι]

/-- Rational NURBS denominator `W(ξ) = ∑ j, w j * b j` for weights `w` and basis values `b`. -/
def weightSum (w b : ι → ℝ) : ℝ := ∑ j, w j * b j

/-- Definitional formula for `NURBS.weightSum`. -/
theorem weightSum_def (w b : ι → ℝ) : weightSum w b = ∑ j, w j * b j := rfl

/-- Vanishing of `NURBS.weightSum` when all weights are zero. -/
@[simp, grind =]
theorem weightSum_zero_left (b : ι → ℝ) : weightSum (0 : ι → ℝ) b = 0 := by simp [weightSum]

/-- Vanishing of `NURBS.weightSum` when all basis values are zero. -/
@[simp, grind =]
theorem weightSum_zero_right (w : ι → ℝ) : weightSum w (0 : ι → ℝ) = 0 := by simp [weightSum]

/-- Homogeneous scaling of `NURBS.weightSum` under scalar scaling of weights. -/
theorem weightSum_smul_left (c : ℝ) (w b : ι → ℝ) :
    weightSum (fun j ↦ c * w j) b = c * weightSum w b := by
  simp [weightSum, mul_assoc, Finset.mul_sum]

/-- Evaluation of `NURBS.weightSum` for constant weights `j ↦ c`. -/
theorem weightSum_const_left (c : ℝ) (b : ι → ℝ) :
    weightSum (fun _ ↦ c) b = c * ∑ j, b j := by simp [weightSum, Finset.mul_sum]

/-- Nonnegativity of `NURBS.weightSum` from nonnegative weights and basis values. -/
theorem weightSum_nonneg {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ weightSum w b :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hb i)

/-- Strict positivity of `NURBS.weightSum` when `w, b ≥ 0` and `0 < w i`, `0 < b i` at some `i`. -/
theorem weightSum_pos {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hpos : ∃ i, 0 < w i ∧ 0 < b i) : 0 < weightSum w b := by
  obtain ⟨i, hwi, hbi⟩ := hpos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw j) (hb j))
    ⟨i, Finset.mem_univ i, mul_pos hwi hbi⟩

/-- Strict positivity of `NURBS.weightSum` from positive weights and a nonnegative partition of
unity `∑ i, b i = 1`. -/
theorem weightSum_pos_of_sum_eq_one {w b : ι → ℝ} (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, b i = 1) : 0 < weightSum w b := by
  have hpos_b : ∃ i, 0 < b i := by
    by_contra hnot
    push Not at hnot
    have hzero : ∀ i, b i = 0 := fun i ↦ le_antisymm (hnot i) (hb i)
    simp [hzero] at hsum
  obtain ⟨i, hbi⟩ := hpos_b
  exact weightSum_pos (fun j ↦ (hw j).le) hb ⟨i, hw i, hbi⟩

/-- Rational NURBS basis function `R_i = (w i * b i) / weightSum w b`. -/
noncomputable def basis (w b : ι → ℝ) (i : ι) : ℝ := (w i * b i) / weightSum w b

/-- Definitional formula for `NURBS.basis`. -/
theorem basis_def (w b : ι → ℝ) : basis w b = fun i ↦ (w i * b i) / weightSum w b := rfl

/-- Pointwise evaluation of `NURBS.basis`. -/
@[simp, grind =]
theorem basis_apply (w b : ι → ℝ) (i : ι) : basis w b i = (w i * b i) / weightSum w b := rfl

/-- Nonnegativity of `NURBS.basis` whenever weights and basis values are nonnegative. -/
theorem basis_nonneg {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (i : ι) :
    0 ≤ basis w b i :=
  div_nonneg (mul_nonneg (hw i) (hb i)) (weightSum_nonneg hw hb)

/-- Upper bound `NURBS.basis w b i ≤ 1` whenever weights and basis values are nonnegative. -/
theorem basis_le_one {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (i : ι) :
    basis w b i ≤ 1 := by
  rw [basis_apply]
  rcases eq_or_lt_of_le (weightSum_nonneg hw hb) with hzero | hpos
  · simp [← hzero]
  · exact (div_le_one hpos).mpr
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw j) (hb j)) (Finset.mem_univ i))

/-- Partition of unity for `NURBS.basis` guarded by `weightSum w b ≠ 0`. -/
theorem sum_basis_eq_one_of_ne_zero {w b : ι → ℝ} (hw : weightSum w b ≠ 0) :
    ∑ i, basis w b i = 1 := by
  simp_rw [basis_apply, ← Finset.sum_div]
  exact div_self hw

/-- Partition of unity for `NURBS.basis` under positive weights and `∑ i, b i = 1`. -/
theorem sum_basis_eq_one {w b : ι → ℝ} (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i)
    (hsum : ∑ i, b i = 1) : ∑ i, basis w b i = 1 :=
  sum_basis_eq_one_of_ne_zero (ne_of_gt (weightSum_pos_of_sum_eq_one hw hb hsum))

/-- Projective scaling invariance of `NURBS.basis` under nonzero uniform scaling of weights. -/
theorem basis_smul_left {c : ℝ} (hc : c ≠ 0) (w b : ι → ℝ) (i : ι) :
    basis (fun j ↦ c * w j) b i = basis w b i := by
  rw [basis_apply, basis_apply, weightSum_smul_left, mul_assoc]
  exact mul_div_mul_left (w i * b i) (weightSum w b) hc

/-- Under constant nonzero weights `j ↦ c` and `∑ j, b j = 1`, `NURBS.basis` recovers `b`. -/
theorem basis_const_eq {c : ℝ} (hc : c ≠ 0) {b : ι → ℝ} (hsum : ∑ j, b j = 1) (i : ι) :
    basis (fun _ ↦ c) b i = b i := by
  rw [basis_apply, weightSum_const_left, hsum, mul_one, mul_div_cancel_left₀ _ hc]

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector-valued NURBS point `∑ i, NURBS.basis w b i • c i` in any real module `E`. -/
noncomputable def point (w b : ι → ℝ) (c : ι → E) : E := ∑ i, basis w b i • c i

/-- Definitional formula for `NURBS.point`. -/
theorem point_def (w b : ι → ℝ) (c : ι → E) : point w b c = ∑ i, basis w b i • c i := rfl

/-- Evaluation of `NURBS.point` with zero control points vanishes. -/
@[simp, grind =]
theorem point_zero_ctrl (w b : ι → ℝ) : point w b (0 : ι → E) = 0 := by simp [point]

/-- Evaluation of `NURBS.point` with constant control points `i ↦ y` returns `y` when
`weightSum w b ≠ 0`. -/
theorem point_const_ctrl {w b : ι → ℝ} (hw : weightSum w b ≠ 0) (y : E) :
    point w b (fun _ ↦ y) = y := by
  rw [point_def, ← Finset.sum_smul, sum_basis_eq_one_of_ne_zero hw, one_smul]

/-- Under constant nonzero weights `j ↦ c` and `∑ j, b j = 1`, `NURBS.point` reduces to
`∑ i, b i • ctrl i`. -/
theorem point_const_weights_eq {c : ℝ} (hc : c ≠ 0) {b : ι → ℝ} (hsum : ∑ j, b j = 1)
    (ctrl : ι → E) : point (fun _ ↦ c) b ctrl = ∑ i, b i • ctrl i := by
  simp_rw [point_def, basis_const_eq hc hsum]

/-- Identification of `NURBS.point` with `Finset.univ.centerMass` for weights `i ↦ w i * b i`. -/
theorem point_eq_centerMass (w b : ι → ℝ) (c : ι → E) :
    point w b c = Finset.univ.centerMass (fun i ↦ w i * b i) c := by
  rw [point_def, Finset.centerMass, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, basis_apply, div_eq_inv_mul, weightSum_def]

/-- **Convex hull property for NURBS**: when `w, b ≥ 0` and `weightSum w b ≠ 0`, `NURBS.point w b c`
lies in `convexHull ℝ (Set.range c)`. -/
theorem point_mem_convexHull {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) (c : ι → E) : point w b c ∈ convexHull ℝ (Set.range c) :=
  (convex_convexHull ℝ (Set.range c)).sum_mem (fun i _ ↦ basis_nonneg hw hb i)
    (sum_basis_eq_one_of_ne_zero hne) fun i _ ↦ subset_convexHull ℝ (Set.range c) ⟨i, rfl⟩

/-- **Linear equivariance of NURBS**: every `ℝ`-linear map `f : E →ₗ[ℝ] F` commutes with
`NURBS.point`. -/
theorem map_point {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (w b : ι → ℝ)
    (c : ι → E) : f (point w b c) = point w b (f ∘ c) := by
  simp [point_def, map_sum, map_smul]

/-- **Affine equivariance of NURBS**: every affine map `f : E →ᵃ[ℝ] F` commutes with
`NURBS.point` whenever `weightSum w b ≠ 0`. -/
theorem affineMap_point {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F)
    {w b : ι → ℝ} (hw : weightSum w b ≠ 0) (c : ι → E) :
    f (point w b c) = point w b (f ∘ c) := by
  rw [point_def, point_def]
  have hsum : ∑ i : ι, basis w b i = 1 := sum_basis_eq_one_of_ne_zero hw
  calc
    f (∑ i : ι, basis w b i • c i)
        = f.linear (∑ i : ι, basis w b i • c i) + f 0 := by
          simpa [vadd_eq_add, add_comm] using f.map_vadd (0 : E) (∑ i : ι, basis w b i • c i)
    _ = (∑ i : ι, basis w b i • f.linear (c i)) + (∑ i : ι, basis w b i) • f 0 := by
          rw [map_sum, hsum, one_smul]
          simp_rw [LinearMap.map_smul]
    _ = ∑ i : ι, basis w b i • (f.linear (c i) + f 0) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          simp_rw [smul_add]
    _ = ∑ i : ι, basis w b i • f (c i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          simpa [vadd_eq_add, add_comm] using (f.map_vadd (0 : E) (c i)).symm

end Module

section OrderedModule

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Lower box bound in an ordered real module: `∀ i, y ≤ c i` implies `y ≤ NURBS.point w b c`
under nonnegative weights/basis values and nonzero `weightSum w b`. -/
theorem le_point_of_le {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) {c : ι → E} {y : E} (hy : ∀ i, y ≤ c i) : y ≤ point w b c := by
  calc
    y = (∑ i : ι, basis w b i) • y := by rw [sum_basis_eq_one_of_ne_zero hne, one_smul]
    _ = ∑ i : ι, basis w b i • y := Finset.sum_smul
    _ ≤ ∑ i : ι, basis w b i • c i :=
      Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_left (hy i) (basis_nonneg hw hb i)

/-- Upper box bound in an ordered real module: `∀ i, c i ≤ y` implies `NURBS.point w b c ≤ y`
under nonnegative weights/basis values and nonzero `weightSum w b`. -/
theorem point_le_of_le {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) {c : ι → E} {y : E} (hy : ∀ i, c i ≤ y) : point w b c ≤ y := by
  calc
    point w b c = ∑ i : ι, basis w b i • c i := point_def w b c
    _ ≤ ∑ i : ι, basis w b i • y :=
      Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_left (hy i) (basis_nonneg hw hb i)
    _ = (∑ i : ι, basis w b i) • y := Finset.sum_smul.symm
    _ = y := by rw [sum_basis_eq_one_of_ne_zero hne, one_smul]

/-- Order-interval enclosure in an ordered real module. -/
theorem point_mem_Icc_of_mem_Icc {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) {c : ι → E} {lo hi : E} (hc : ∀ i, c i ∈ Set.Icc lo hi) :
    point w b c ∈ Set.Icc lo hi :=
  ⟨le_point_of_le hw hb hne fun i ↦ (hc i).1, point_le_of_le hw hb hne fun i ↦ (hc i).2⟩

end OrderedModule

section Coordinates

/-- Coordinate evaluation of `NURBS.point` in function spaces `α → ℝ`. -/
@[simp, grind =]
theorem point_pi_apply {α : Type*} (w b : ι → ℝ) (c : ι → α → ℝ) (a : α) :
    point w b c a = ∑ i, basis w b i * c i a := by simp [point_def]

/-- Coordinate evaluation of `NURBS.point` in `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem point_euclidean_apply {d : ℕ} (w b : ι → ℝ) (c : ι → EuclideanSpace ℝ (Fin d))
    (j : Fin d) : point w b c j = ∑ i, basis w b i * c i j := by simp [point_def]

/-- Componentwise lower box bound for `NURBS.point` in `EuclideanSpace ℝ (Fin d)`. -/
theorem le_point_euclidean_of_le {d : ℕ} {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) {c : ι → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i, y ≤ c i) : y ≤ point w b c := by
  intro j
  have hcoord : y j ≤ ∑ i : ι, basis w b i * c i j :=
    le_point_of_le hw hb hne (c := fun i ↦ c i j) (fun i ↦ hy i j)
  simpa [point_euclidean_apply] using hcoord

/-- Componentwise upper box bound for `NURBS.point` in `EuclideanSpace ℝ (Fin d)`. -/
theorem point_euclidean_le_of_le {d : ℕ} {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i)
    (hne : weightSum w b ≠ 0) {c : ι → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ i, c i ≤ y) : point w b c ≤ y := by
  intro j
  have hcoord : (∑ i : ι, basis w b i * c i j) ≤ y j :=
    point_le_of_le hw hb hne (c := fun i ↦ c i j) (fun i ↦ hy i j)
  simpa [point_euclidean_apply] using hcoord

/-- Coordinatewise box enclosure for `NURBS.point` in `EuclideanSpace ℝ (Fin d)`. -/
theorem point_euclidean_mem_Icc_of_mem_Icc {d : ℕ} {w b : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, 0 ≤ b i) (hne : weightSum w b ≠ 0) {c : ι → EuclideanSpace ℝ (Fin d)}
    {lo hi : EuclideanSpace ℝ (Fin d)} (hc : ∀ i, c i ∈ Set.Icc lo hi) :
    point w b c ∈ Set.Icc lo hi :=
  ⟨le_point_euclidean_of_le hw hb hne fun i ↦ (hc i).1,
    point_euclidean_le_of_le hw hb hne fun i ↦ (hc i).2⟩

end Coordinates

/-- Non-degenerate NURBS witness on `Fin 2` with non-constant positive weights `![1, 2]` and
planar Euclidean control points. -/
theorem exists_nurbs_partition_witness :
    ∃ (w b : Fin 2 → ℝ) (c : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < w i) ∧ (∃ i j, w i ≠ w j) ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1) ∧
        0 < weightSum w b ∧ (∀ i, 0 ≤ basis w b i) ∧ (∑ i, basis w b i = 1) ∧
        point w b c ∈ convexHull ℝ (Set.range c) := by
  let w : Fin 2 → ℝ := ![1, 2]
  let b : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1]]
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hsum : ∑ i, b i = 1 := by simp [b]; norm_num
  have hW : 0 < weightSum w b := weightSum_pos_of_sum_eq_one hw_pos hb_nonneg hsum
  refine ⟨w, b, c, hw_pos, ⟨0, 1, by norm_num [w]⟩, hb_nonneg, hsum, hW,
    fun i ↦ basis_nonneg (fun j ↦ (hw_pos j).le) hb_nonneg i,
    sum_basis_eq_one hw_pos hb_nonneg hsum,
    point_mem_convexHull (fun j ↦ (hw_pos j).le) hb_nonneg (ne_of_gt hW) c⟩

/-- Negative-weight counterexample for NURBS nonnegativity with `0 ≤ b`, `∑ b = 1`, and
`0 < weightSum w b`. -/
theorem exists_not_nurbs_pos_of_neg_weight :
    ∃ (w b : Fin 2 → ℝ), (∃ i, w i < 0) ∧ (∀ i, 0 ≤ b i) ∧ (∑ i, b i = 1) ∧
      0 < weightSum w b ∧ ∃ i, basis w b i < 0 := by
  let w : Fin 2 → ℝ := ![-1, 3]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  refine ⟨w, b, ⟨0, by norm_num [w]⟩, fun i ↦ by fin_cases i <;> norm_num [b],
    by simp [b]; norm_num, ?_, 0, ?_⟩
  · simp [weightSum, w, b]
  · simp [basis_apply, weightSum, w, b]; norm_num

end Fintype

end NURBS

/-! ### 3. Isoparametric Galerkin Spaces -/

namespace Isoparametric

/-- Pushforward basis `i ↦ (x ↦ ψ_hat i (F.symm x))` along an equivalence `F : Ω_hat ≃ Ω`. -/
def pushforward {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) (i : ι) (x : Ω) :
    ℝ := ψ_hat i (F.symm x)

/-- Definitional formula for `Isoparametric.pushforward`. -/
theorem pushforward_def {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) :
    pushforward F ψ_hat = fun i x ↦ ψ_hat i (F.symm x) := rfl

/-- Pointwise evaluation of `Isoparametric.pushforward`. -/
@[simp, grind =]
theorem pushforward_apply {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (i : ι) (x : Ω) : pushforward F ψ_hat i x = ψ_hat i (F.symm x) := rfl

/-- Evaluation of a pushed-forward basis function on `F ξ` recovers `ψ_hat i ξ`. -/
theorem pushforward_apply_map {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (i : ι) (ξ : Ω_hat) : pushforward F ψ_hat i (F ξ) = ψ_hat i ξ := by simp [pushforward_apply]

/-- Pushforward along the identity equivalence equals `ψ_hat`. -/
@[simp]
theorem pushforward_refl {Ω ι : Type*} (ψ_hat : ι → Ω → ℝ) :
    pushforward (Equiv.refl Ω) ψ_hat = ψ_hat := rfl

/-- Pushforward is functorial under composition of equivalences. -/
theorem pushforward_trans {Ω₀ Ω₁ Ω₂ ι : Type*} (F₁ : Ω₀ ≃ Ω₁) (F₂ : Ω₁ ≃ Ω₂)
    (ψ_hat : ι → Ω₀ → ℝ) :
    pushforward (F₁.trans F₂) ψ_hat = pushforward F₂ (pushforward F₁ ψ_hat) := rfl

/-- Reference Galerkin space spanned by `ψ_hat : ι → Ω_hat → ℝ` inside `Ω_hat → ℝ`. -/
def refSpace {Ω_hat ι : Type*} (ψ_hat : ι → Ω_hat → ℝ) : Submodule ℝ (Ω_hat → ℝ) :=
  Submodule.span ℝ (Set.range ψ_hat)

/-- Definitional formula for `Isoparametric.refSpace`. -/
theorem refSpace_def {Ω_hat ι : Type*} (ψ_hat : ι → Ω_hat → ℝ) :
    refSpace ψ_hat = Submodule.span ℝ (Set.range ψ_hat) := rfl

/-- Every generator `ψ_hat i` belongs to `Isoparametric.refSpace ψ_hat`. -/
theorem mem_refSpace {Ω_hat ι : Type*} (ψ_hat : ι → Ω_hat → ℝ) (i : ι) :
    ψ_hat i ∈ refSpace ψ_hat := Submodule.subset_span ⟨i, rfl⟩

/-- Any function pointwise equal to `∑ i, c i * ψ_hat i ξ` belongs to `Isoparametric.refSpace`. -/
theorem mem_refSpace_of_eq_sum {ι Ω_hat : Type*} [Fintype ι] (ψ_hat : ι → Ω_hat → ℝ)
    (c : ι → ℝ) {u : Ω_hat → ℝ} (hu : ∀ ξ, u ξ = ∑ i, c i * ψ_hat i ξ) :
    u ∈ refSpace ψ_hat := by
  have heq : u = ∑ i : ι, c i • ψ_hat i := by ext ξ; simp [hu ξ, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (mem_refSpace ψ_hat i)

/-- Physical isoparametric Galerkin space spanned by the pushforward basis along `F : Ω_hat ≃ Ω`. -/
def space {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (Set.range (pushforward F ψ_hat))

/-- Definitional formula for `Isoparametric.space`. -/
theorem space_def {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) :
    space F ψ_hat = Submodule.span ℝ (Set.range (pushforward F ψ_hat)) := rfl

/-- Every pushed-forward basis function belongs to `Isoparametric.space F ψ_hat`. -/
theorem pushforward_mem_space {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (i : ι) : pushforward F ψ_hat i ∈ space F ψ_hat := Submodule.subset_span ⟨i, rfl⟩

/-- Membership in `Isoparametric.space F ψ_hat` is equivalent to `v ∘ F ∈ refSpace ψ_hat`. -/
theorem mem_space_iff_comp_mem_refSpace {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω)
    (ψ_hat : ι → Ω_hat → ℝ) {v : Ω → ℝ} : v ∈ space F ψ_hat ↔ (v ∘ F) ∈ refSpace ψ_hat := by
  let e : (Ω → ℝ) ≃ₗ[ℝ] (Ω_hat → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ F
  have himg : Set.image e.toLinearMap (Set.range (pushforward F ψ_hat)) = Set.range ψ_hat := by
    ext u
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_toLinearMap, e,
      LinearEquiv.funCongrLeft_apply]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, by ext ξ; simp⟩
    · rintro ⟨i, rfl⟩; exact ⟨pushforward F ψ_hat i, ⟨i, rfl⟩, by ext ξ; simp⟩
  have hmap : (space F ψ_hat).map e.toLinearMap = refSpace ψ_hat := by
    rw [space_def, Submodule.map_span, himg, refSpace_def]
  constructor
  · intro hv; rw [← hmap]; exact Submodule.mem_map_of_mem hv
  · intro hv
    rw [← hmap, Submodule.mem_map] at hv
    obtain ⟨w, hw, hwe⟩ := hv
    exact (e.injective hwe) ▸ hw

/-- Pushforward `u ∘ F.symm` of any `u ∈ Isoparametric.refSpace ψ_hat` lies in
`Isoparametric.space F ψ_hat`. -/
theorem mem_space_comp_symm {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω)
    (ψ_hat : ι → Ω_hat → ℝ) (u : refSpace ψ_hat) : (u.val ∘ F.symm) ∈ space F ψ_hat := by
  rw [mem_space_iff_comp_mem_refSpace]
  have hcomp : (u.val ∘ F.symm) ∘ F = u.val := by ext ξ; simp
  rw [hcomp]
  exact u.property

/-- Explicit linear isomorphism `Isoparametric.space F ψ_hat ≃ₗ[ℝ] Isoparametric.refSpace ψ_hat`
given by pullback `v ↦ v ∘ F` and inverse pushforward `u ↦ u ∘ F.symm`. -/
def pullbackEquiv {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) :
    space F ψ_hat ≃ₗ[ℝ] refSpace ψ_hat where
  toFun v := ⟨v.val ∘ F, (mem_space_iff_comp_mem_refSpace F ψ_hat).mp v.property⟩
  invFun u := ⟨u.val ∘ F.symm, mem_space_comp_symm F ψ_hat u⟩
  left_inv v := by ext x; simp
  right_inv u := by ext ξ; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `Isoparametric.pullbackEquiv`. -/
theorem pullbackEquiv_def {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) :
    pullbackEquiv F ψ_hat =
      { toFun := fun v ↦ ⟨v.val ∘ F, (mem_space_iff_comp_mem_refSpace F ψ_hat).mp v.property⟩
        invFun := fun u ↦ ⟨u.val ∘ F.symm, mem_space_comp_symm F ψ_hat u⟩
        left_inv := fun v ↦ by ext x; simp
        right_inv := fun u ↦ by ext ξ; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

/-- Underlying function equality for `Isoparametric.pullbackEquiv`. -/
theorem coe_pullbackEquiv {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (v : space F ψ_hat) : (pullbackEquiv F ψ_hat v : Ω_hat → ℝ) = v.val ∘ F := rfl

/-- Underlying function equality for `(Isoparametric.pullbackEquiv F ψ_hat).symm`. -/
theorem coe_pullbackEquiv_symm {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (u : refSpace ψ_hat) : ((pullbackEquiv F ψ_hat).symm u : Ω → ℝ) = u.val ∘ F.symm := rfl

/-- Pointwise evaluation of `Isoparametric.pullbackEquiv`. -/
@[simp, grind =]
theorem pullbackEquiv_apply {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (v : space F ψ_hat) (ξ : Ω_hat) : (pullbackEquiv F ψ_hat v : Ω_hat → ℝ) ξ = v.val (F ξ) := rfl

/-- Pointwise evaluation of `(Isoparametric.pullbackEquiv F ψ_hat).symm`. -/
@[simp, grind =]
theorem pullbackEquiv_symm_apply {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ)
    (u : refSpace ψ_hat) (x : Ω) :
    ((pullbackEquiv F ψ_hat).symm u : Ω → ℝ) x = u.val (F.symm x) := rfl

/-- Over the identity equivalence, `Isoparametric.pullbackEquiv` acts pointwise as the identity. -/
theorem pullbackEquiv_refl_apply {Ω ι : Type*} (ψ_hat : ι → Ω → ℝ)
    (v : space (Equiv.refl Ω) ψ_hat) (x : Ω) :
    (pullbackEquiv (Equiv.refl Ω) ψ_hat v : Ω → ℝ) x = v.val x := rfl

/-- Functorial action of `Isoparametric.pullbackEquiv` under composition of equivalences. -/
theorem pullbackEquiv_trans_apply {Ω₀ Ω₁ Ω₂ ι : Type*} (F₁ : Ω₀ ≃ Ω₁) (F₂ : Ω₁ ≃ Ω₂)
    (ψ_hat : ι → Ω₀ → ℝ) (v : space (F₁.trans F₂) ψ_hat) (ξ : Ω₀) :
    (pullbackEquiv (F₁.trans F₂) ψ_hat v : Ω₀ → ℝ) ξ =
      (pullbackEquiv F₁ ψ_hat
        ⟨v.val ∘ F₂, (mem_space_iff_comp_mem_refSpace F₁ ψ_hat).mpr (by
          have hv := (mem_space_iff_comp_mem_refSpace (F₁.trans F₂) ψ_hat).mp v.property
          simpa [Function.comp_def] using hv)⟩ : Ω₀ → ℝ) ξ := rfl

/-- Finite-dimensionality of `Isoparametric.space F ψ_hat` when `ι` is finite. -/
theorem finite_space {Ω_hat Ω ι : Type*} [Finite ι] (F : Ω_hat ≃ Ω)
    (ψ_hat : ι → Ω_hat → ℝ) : Module.Finite ℝ (space F ψ_hat) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range (pushforward F ψ_hat))

/-- Equality of dimensions between the physical isoparametric space and reference space. -/
theorem finrank_space_eq_finrank_refSpace {Ω_hat Ω ι : Type*} (F : Ω_hat ≃ Ω)
    (ψ_hat : ι → Ω_hat → ℝ) :
    Module.finrank ℝ (space F ψ_hat) = Module.finrank ℝ (refSpace ψ_hat) :=
  (pullbackEquiv F ψ_hat).finrank_eq

/-- **Isoparametric coordinate containment (rational NURBS space)**: if `c ∘ F` equals
`∑ i, NURBS.basis w (fun j ↦ b_hat j ξ) i * ctrl i`, then `c` belongs to the isoparametric NURBS
Galerkin space `Isoparametric.space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i)`. -/
theorem coord_mem_space {ι Ω_hat Ω : Type*} [Fintype ι] (F : Ω_hat ≃ Ω)
    (b_hat : ι → Ω_hat → ℝ) (w : ι → ℝ) (ctrl : ι → ℝ) (c : Ω → ℝ)
    (hc : ∀ ξ, c (F ξ) = ∑ i, NURBS.basis w (fun j ↦ b_hat j ξ) i * ctrl i) :
    (fun x ↦ c x) ∈ space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i) := by
  rw [mem_space_iff_comp_mem_refSpace]
  refine mem_refSpace_of_eq_sum _ ctrl fun ξ ↦ ?_
  rw [Function.comp_apply, hc ξ]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Isoparametric coordinate containment (constant nonzero weights)**: if `w₀ ≠ 0` and
`∀ ξ, ∑ j, ψ_hat j ξ = 1`, any coordinate `c` whose pullback equals
`∑ i, NURBS.basis (fun _ ↦ w₀) (fun j ↦ ψ_hat j ξ) i * ctrl i` belongs to `space F ψ_hat`. -/
theorem coord_mem_space_of_const_weight {ι Ω_hat Ω : Type*} [Fintype ι] (F : Ω_hat ≃ Ω)
    (ψ_hat : ι → Ω_hat → ℝ) {w₀ : ℝ} (hw₀ : w₀ ≠ 0) (hsum : ∀ ξ, ∑ j, ψ_hat j ξ = 1)
    (ctrl : ι → ℝ) (c : Ω → ℝ)
    (hc : ∀ ξ, c (F ξ) = ∑ i, NURBS.basis (fun _ ↦ w₀) (fun j ↦ ψ_hat j ξ) i * ctrl i) :
    (fun x ↦ c x) ∈ space F ψ_hat := by
  rw [mem_space_iff_comp_mem_refSpace]
  refine mem_refSpace_of_eq_sum ψ_hat ctrl fun ξ ↦ ?_
  rw [Function.comp_apply, hc ξ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NURBS.basis_const_eq hw₀ (hsum ξ) i, mul_comm]

/-- **Euclidean isoparametric coordinate containment**: for any NURBS geometry equivalence
`F : Ω_hat ≃ Ω` onto `Ω : Set (EuclideanSpace ℝ (Fin d))`, every Euclidean coordinate function
`x ↦ (x : EuclideanSpace ℝ (Fin d)) k` lies in the isoparametric NURBS Galerkin space. -/
theorem euclideanCoord_mem_space {ι : Type*} [Fintype ι] {d : ℕ} {Ω_hat : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (F : Ω_hat ≃ Ω) (b_hat : ι → Ω_hat → ℝ) (w : ι → ℝ)
    (ctrl : ι → EuclideanSpace ℝ (Fin d))
    (hF : ∀ ξ, (F ξ : EuclideanSpace ℝ (Fin d)) = NURBS.point w (fun j ↦ b_hat j ξ) ctrl)
    (k : Fin d) :
    (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin d)) k) ∈
      space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i) := by
  refine coord_mem_space F b_hat w (fun i ↦ ctrl i k) (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin d)) k)
    fun ξ ↦ ?_
  have hval := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p k) (hF ξ)
  simpa [NURBS.point_euclidean_apply] using hval

/-- **Euclidean isoparametric coordinate containment (constant nonzero weights)**: specialization of
`Isoparametric.euclideanCoord_mem_space` to `Isoparametric.space F ψ_hat`. -/
theorem euclideanCoord_mem_space_of_const_weight {ι : Type*} [Fintype ι] {d : ℕ} {Ω_hat : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (F : Ω_hat ≃ Ω) (ψ_hat : ι → Ω_hat → ℝ) {w₀ : ℝ}
    (hw₀ : w₀ ≠ 0) (hsum : ∀ ξ, ∑ j, ψ_hat j ξ = 1) (ctrl : ι → EuclideanSpace ℝ (Fin d))
    (hF : ∀ ξ, (F ξ : EuclideanSpace ℝ (Fin d)) =
      NURBS.point (fun _ ↦ w₀) (fun j ↦ ψ_hat j ξ) ctrl)
    (k : Fin d) : (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin d)) k) ∈ space F ψ_hat := by
  refine coord_mem_space_of_const_weight F ψ_hat hw₀ hsum (fun i ↦ ctrl i k)
    (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin d)) k) fun ξ ↦ ?_
  have hval := congrArg (fun p : EuclideanSpace ℝ (Fin d) ↦ p k) (hF ξ)
  simpa [NURBS.point_euclidean_apply] using hval

/-- Nontrivial curved-domain isoparametric witness on `Set.Icc (0 : ℝ) 1` mapped into
`EuclideanSpace ℝ (Fin 2)` via rational NURBS with non-constant weights `![1, 2]`: verifies
`Nontrivial Ω`, finite dimensionality, coordinate membership in the NURBS space, and
non-membership of the first coordinate in the unweighted affine B-spline space. -/
theorem exists_isoparametric_coord_witness :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : Set.Icc (0 : ℝ) 1 ≃ Ω)
      (b_hat : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ) (w : Fin 2 → ℝ)
      (ctrl : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      Nontrivial Ω ∧
        (∀ ξ, (F ξ : EuclideanSpace ℝ (Fin 2)) = NURBS.point w (fun j ↦ b_hat j ξ) ctrl) ∧
        Module.Finite ℝ (space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i)) ∧
        (∀ k : Fin 2, (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin 2)) k) ∈
          space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i)) ∧
        (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) ∉ space F b_hat := by
  let b_hat : Fin 2 → Set.Icc (0 : ℝ) 1 → ℝ := fun i ξ ↦ if i = 0 then 1 - ξ.val else ξ.val
  let w : Fin 2 → ℝ := ![1, 2]
  let ctrl : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 2]]
  let G : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ ↦ NURBS.point w (fun j ↦ b_hat j ξ) ctrl
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Set.range G
  have hW_eq : ∀ ξ : Set.Icc (0 : ℝ) 1, NURBS.weightSum w (fun j ↦ b_hat j ξ) = 1 + ξ.val := by
    intro ξ
    simp [NURBS.weightSum, Fin.sum_univ_two, w, b_hat]
    ring
  have hG0_eq : ∀ ξ : Set.Icc (0 : ℝ) 1, G ξ 0 = (2 * ξ.val) / (1 + ξ.val) := by
    intro ξ
    simp [G, NURBS.point_euclidean_apply, Fin.sum_univ_two, NURBS.basis_apply, hW_eq, w, b_hat,
      ctrl]
  have hG_inj : Function.Injective G := by
    intro ξ₁ ξ₂ heq
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    rw [hG0_eq ξ₁, hG0_eq ξ₂] at h0
    have hpos1 : (0 : ℝ) < 1 + ξ₁.val := by linarith [ξ₁.property.1]
    have hpos2 : (0 : ℝ) < 1 + ξ₂.val := by linarith [ξ₂.property.1]
    field_simp [hpos1.ne', hpos2.ne'] at h0
    exact Subtype.ext (by linarith)
  have hbij : Function.Bijective (fun ξ : Set.Icc (0 : ℝ) 1 ↦ (⟨G ξ, ⟨ξ, rfl⟩⟩ : Ω)) := by
    refine ⟨fun ξ₁ ξ₂ h ↦ hG_inj (congrArg Subtype.val h), fun y ↦ ?_⟩
    obtain ⟨ξ, hξ⟩ := y.property
    exact ⟨ξ, Subtype.ext hξ⟩
  let F : Set.Icc (0 : ℝ) 1 ≃ Ω := Equiv.ofBijective _ hbij
  have hF : ∀ ξ, (F ξ : EuclideanSpace ℝ (Fin 2)) = G ξ := fun _ ↦ rfl
  have hNontriv : Nontrivial Ω := by
    refine ⟨⟨F ⟨0, by norm_num⟩, F ⟨1, by norm_num⟩, fun h ↦ ?_⟩⟩
    have h01 := congrArg Subtype.val (F.injective h)
    norm_num at h01
  have hnot_mem : (fun x : Ω ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) ∉ space F b_hat := by
    intro hmem
    rw [mem_space_iff_comp_mem_refSpace, refSpace_def, Submodule.mem_span_range_iff_exists_fun]
      at hmem
    obtain ⟨c, hc⟩ := hmem
    have eval_at : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (2 * t) / (1 + t) = c 0 * (1 - t) + c 1 * t := by
      intro t ht
      have hv := congrFun hc ⟨t, ht⟩
      simpa [Function.comp_apply, hF, hG0_eq, Finset.sum_apply, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul, b_hat] using hv.symm
    have e0 := eval_at 0 (by norm_num)
    have e1 := eval_at 1 (by norm_num)
    have eh := eval_at (1 / 2) (by norm_num)
    norm_num at e0 e1 eh
    linarith
  refine ⟨Ω, F, b_hat, w, ctrl, hNontriv, hF,
    finite_space F (fun i ξ ↦ NURBS.basis w (fun j ↦ b_hat j ξ) i),
    fun k ↦ euclideanCoord_mem_space F b_hat w ctrl hF k, hnot_mem⟩

end Isoparametric

end
