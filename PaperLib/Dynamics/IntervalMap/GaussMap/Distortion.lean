module

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Mathlib.Dynamics.BirkhoffSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Gauss Map Differentiability, Bounded Distortion, and Two-Step Cylinder Nesting

Develops the differential, distortion, and topological nesting theory of the classical Gauss map
`GenContFract.gaussMap` (`T(x) = Int.fract x⁻¹`) on fundamental continued-fraction cylinders
`cylinder`, `openCylinder`, and `closedCylinder`:

1. **Möbius parametrization derivatives and composition**: composition law
   `cylinderParamEval_add`, `Ioo 0 1` invariance, and the exact derivative
   `HasDerivAt (cylinderParamEval a n) ((-1) ^ n / (q_n + t q_{n-1}) ^ 2) t`.
2. **Gauss-map iterate dynamics and derivatives on open cylinders**: branch formula on
   `openCylinder a 1`, derivatives of `gaussMap` on `openCylinder a 1` and at irrationals in
   `(0, 1)`, inverse correspondence between `gaussMap^[n]` and `cylinderParamEval a n` on
   `openCylinder a n`, the exact iterated derivative
   `HasDerivAt (gaussMap^[n]) ((-1) ^ n * (q_n + T^n(x) q_{n-1}) ^ 2) x`, and the Birkhoff
   cocycle identity for `Real.log |deriv (gaussMap^[n]) x|`.
3. **Bounded distortion and derivative-length bounds**: strict and non-strict two-sided bounds
   `q_n ^ 2 ≤ |deriv (gaussMap^[n]) x| ≤ (q_n + q_{n-1}) ^ 2 ≤ 4 q_n ^ 2` (strict on `(0, 1)` when
   `1 ≤ n`), exact `sInf` and `sSup` over `openCylinder a n`, distortion ratio `≤ 4`, logarithmic
   distortion `≤ Real.log 4`, and two-sided comparison with `Metric.diam (cylinder a n)`.
4. **Two-step interior nesting, closure separation, and ball covering**:
   `closedCylinder a n ⊆ openCylinder a m` for `m + 2 ≤ n`, disjointness of closed cylinders when
   prefixes differ at or before `m`, and the universal `≤ 4` covering bound for pairwise disjoint
   bounded order-connected real intervals of diameter at least `L` intersecting `Metric.ball x r`
   (`r ≤ L`), specialized to `cylinder`.

## Main declarations

- **Parametrization & derivatives**: `cylinderParamEval_nonneg`, `cylinderParamEval_add`,
  `cylinderParamEval_mem_Ioo`, `cylinderParamEval_mem_openCylinder`, `hasDerivAt_cylinderParamEval`,
  `deriv_cylinderParamEval`, `abs_deriv_cylinderParamEval`.
- **Gauss-map iterate derivatives & Birkhoff cocycle**: `hasDerivAt_gaussMap_of_mem_openCylinder`,
  `deriv_gaussMap_of_mem_openCylinder`, `abs_deriv_gaussMap_of_mem_openCylinder`,
  `log_abs_deriv_gaussMap_of_mem_openCylinder`, `hasDerivAt_gaussMap_of_irrational`,
  `log_abs_deriv_gaussMap_of_irrational`, `iterate_gaussMap_cylinderParamEval`,
  `iterate_gaussMap_cylinderParamEval_of_le`, `iterate_gaussMap_mem_Ioo_of_mem_openCylinder`,
  `cylinderParamEval_iterate_gaussMap_of_mem_openCylinder`, `image_iterate_gaussMap_openCylinder`,
  `bijOn_iterate_gaussMap_openCylinder`, `iterate_gaussMap_mem_openCylinder_of_le`,
  `image_iterate_gaussMap_openCylinder_of_le`, `iterate_gaussMap_mem_openCylinder_one_of_lt`,
  `iterate_gaussMap_eq_div_of_mem_openCylinder`, `hasDerivAt_iterate_gaussMap_of_mem_openCylinder`,
  `deriv_iterate_gaussMap_of_mem_openCylinder`, `abs_deriv_iterate_gaussMap_of_mem_openCylinder`,
  `deriv_iterate_gaussMap_eq_prod`, `log_abs_deriv_iterate_gaussMap_eq_sum`,
  `log_abs_deriv_iterate_gaussMap_eq_neg_two_mul_sum`,
  `log_abs_deriv_iterate_gaussMap_eq_birkhoffSum`.
- **Bounded distortion & length comparison**: `sq_cfDenSeq_le_abs_deriv_iterate_gaussMap`,
  `sq_cfDenSeq_lt_abs_deriv_iterate_gaussMap`, `abs_deriv_iterate_gaussMap_le_sq_add`,
  `abs_deriv_iterate_gaussMap_lt_sq_add`, `abs_deriv_iterate_gaussMap_le_four_mul_sq`,
  `sInf_abs_deriv_iterate_gaussMap_openCylinder`, `sSup_abs_deriv_iterate_gaussMap_openCylinder`,
  `abs_deriv_iterate_gaussMap_div_le_four`, `abs_log_abs_deriv_iterate_gaussMap_sub_le`,
  `inv_abs_deriv_le_two_mul_diam_cylinder`, `diam_cylinder_le_two_mul_inv_abs_deriv`,
  `inv_le_diam_cylinder_of_abs_deriv_le`, `inv_le_cylinderRight_sub_cylinderLeft_of_abs_deriv_le`,
  `one_div_add_prev_sq_lt_diam_cylinder`, `diam_cylinder_lt_one_div_sq`.
- **Two-step nesting, separation & covering**: `closedCylinder_subset_openCylinder_of_add_two_le`,
  `disjoint_closedCylinder_of_exists_le_ne_of_add_two_le`, `ordConnected_cylinder`,
  `isBounded_cylinder`, `card_filter_inter_ball_le_four`,
  `card_filter_cylinder_inter_ball_le_four`.

## References

* Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing partial
  quotients*, arXiv:2111.02694 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology GenContFract

namespace PaperLib.GenContFract

/-! ### Möbius Parametrization Composition and Derivatives -/

section ParametrizationCalculus

private lemma cfDenSeq_real_pos {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)

private lemma cfDenPrev_real_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : (0 : ℝ) < cfDenPrev a n := by
  rw [cfDenPrev_eq_sub_one a hn]; exact cfDenSeq_real_pos fun j h1 h2 ↦ ha j h1 (by omega)

private lemma cylinderParamEval_den_pos_local {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    0 < (cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ) :=
  add_pos_of_pos_of_nonneg (cfDenSeq_real_pos ha) (mul_nonneg ht (Nat.cast_nonneg _))

private lemma cassini_real_local (a : ℕ → ℕ) (n : ℕ) :
    (cfNumZeroPrev a n : ℝ) * (cfDenSeq a n : ℝ) -
      (cfNumSeqInt 0 a n : ℝ) * (cfDenPrev a n : ℝ) = (-1 : ℝ) ^ n := by
  exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub a n

/-- Nonnegativity of `cylinderParamEval a n t` for `0 ≤ t` when `1 ≤ a j` (`1 ≤ j ≤ n`). -/
theorem cylinderParamEval_nonneg {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cylinderParamEval a n t := by
  rw [cylinderParamEval_def]
  have hnum : 0 ≤ (cfNumSeqInt 0 a n : ℝ) + t * (cfNumZeroPrev a n : ℝ) :=
    add_nonneg (by exact_mod_cast cfNumSeqInt_zero_nonneg a n)
      (mul_nonneg ht (by exact_mod_cast cfNumZeroPrev_nonneg a n))
  exact div_nonneg hnum (cylinderParamEval_den_pos_local ha ht).le

/-- Concatenation composition law for Möbius cylinder parametrizations:
`cylinderParamEval a (m + k) t = cylinderParamEval a m (cylinderParamEval (fun i ↦ a (m + i)) k t)`.
-/
theorem cylinderParamEval_add {a : ℕ → ℕ} {m k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ m + k → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    cylinderParamEval a (m + k) t =
      cylinderParamEval a m (cylinderParamEval (fun i ↦ a (m + i)) k t) := by
  have ham : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  have hak : ∀ j, 1 ≤ j → j ≤ k → 1 ≤ a (m + j) :=
    fun j h1 h2 ↦ ha (m + j) (by omega) (by omega)
  have hnonneg : 0 ≤ cylinderParamEval (fun i ↦ a (m + i)) k t :=
    cylinderParamEval_nonneg hak ht
  rw [cylinderParamEval_eq_foldr ha ht, cylinderParamEval_eq_foldr ham hnonneg,
    cylinderParamEval_eq_foldr hak ht, List.range_add, List.map_append, List.foldr_append]
  congr 1; simp only [List.map_map]; congr 2

/-- `cylinderParamEval a n` maps `(0, 1)` into `(0, 1)` whenever `1 ≤ a j` (`1 ≤ j ≤ n`). -/
theorem cylinderParamEval_mem_Ioo {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : cylinderParamEval a n t ∈ Ioo (0 : ℝ) 1 :=
  openCylinder_subset_Ioo_zero_one ha (by rw [openCylinder_eq_image ha]; exact ⟨t, ht, rfl⟩)

/-- `cylinderParamEval a n` maps `(0, 1)` into `openCylinder a n`. -/
theorem cylinderParamEval_mem_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cylinderParamEval a n t ∈ openCylinder a n := by
  rw [openCylinder_eq_image ha]; exact ⟨t, ht, rfl⟩

/-- Exact derivative of the Möbius cylinder parametrization on `[0, ∞)`:
`HasDerivAt (cylinderParamEval a n) ((-1) ^ n / (q_n + t q_{n-1}) ^ 2) t`. -/
theorem hasDerivAt_cylinderParamEval {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (cylinderParamEval a n)
      ((-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) ^ 2) t := by
  let p : ℝ := cfNumSeqInt 0 a n
  let p' : ℝ := cfNumZeroPrev a n
  let q : ℝ := cfDenSeq a n
  let q' : ℝ := cfDenPrev a n
  have hnum : HasDerivAt (fun s : ℝ ↦ p + s * p') p' t := by
    simpa using (hasDerivAt_id t |>.mul_const p').const_add p
  have hden : HasDerivAt (fun s : ℝ ↦ q + s * q') q' t := by
    simpa using (hasDerivAt_id t |>.mul_const q').const_add q
  have hdiv := hnum.div hden (cylinderParamEval_den_pos_local ha ht).ne'
  have hfun : ((fun s : ℝ ↦ p + s * p') / fun s : ℝ ↦ q + s * q') = cylinderParamEval a n := by
    ext s; exact (cylinderParamEval_def a n s).symm
  rw [hfun] at hdiv
  have hval : (p' * (q + t * q') - (p + t * p') * q') / (q + t * q') ^ 2 =
      (-1 : ℝ) ^ n / (q + t * q') ^ 2 := by
    congr 1; linear_combination cassini_real_local a n
  rwa [hval] at hdiv

/-- Derivative value `deriv (cylinderParamEval a n) t` for `0 ≤ t`. -/
theorem deriv_cylinderParamEval {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    deriv (cylinderParamEval a n) t =
      (-1 : ℝ) ^ n / ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) ^ 2 :=
  (hasDerivAt_cylinderParamEval ha ht).deriv

/-- Absolute derivative `|deriv (cylinderParamEval a n) t|` for `0 ≤ t`. -/
theorem abs_deriv_cylinderParamEval {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : 0 ≤ t) :
    |deriv (cylinderParamEval a n) t| =
      1 / ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) ^ 2 := by
  rw [deriv_cylinderParamEval ha ht, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (sq_pos_of_pos (cylinderParamEval_den_pos_local ha ht))]

end ParametrizationCalculus

/-! ### Gauss-Map Iterate Dynamics, Derivatives, and Birkhoff Cocycle -/

section IterateDynamics

private lemma openCylinder_one_eq_Ioo (a : ℕ → ℕ) :
    openCylinder a 1 = Ioo (1 / ((a 1 : ℝ) + 1)) (1 / (a 1 : ℝ)) := by
  rw [← interior_cylinder, cylinder_one, interior_Ioc]

/-- On the open `1`-cylinder `openCylinder a 1` (`1 ≤ a 1`), `gaussMap x = x⁻¹ - a 1`. -/
theorem gaussMap_eq_inv_sub_of_mem_openCylinder {a : ℕ → ℕ} {x : ℝ} (ha : 1 ≤ a 1)
    (hx : x ∈ openCylinder a 1) : gaussMap x = x⁻¹ - (a 1 : ℝ) := by
  rw [openCylinder_one_eq_Ioo] at hx
  have hx' : x ∈ Ioo ((1 : ℝ) / (((a 1 : ℤ) : ℝ) + 1)) ((1 : ℝ) / ((a 1 : ℤ) : ℝ)) := by
    simpa using hx
  have hgm := (genGaussMap_eq_on_Ioo (α := (1 : ℝ)) zero_lt_one
    (by exact_mod_cast ha : (1 : ℤ) ≤ (a 1 : ℤ)) hx').2
  simpa [gaussMap_def, one_div] using hgm

/-- **Differentiability of `gaussMap` on an open `1`-cylinder**: for `1 ≤ a 1` and
`x ∈ openCylinder a 1`, `HasDerivAt gaussMap (-(x ^ 2)⁻¹) x`. -/
theorem hasDerivAt_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {x : ℝ} (ha : 1 ≤ a 1)
    (hx : x ∈ openCylinder a 1) : HasDerivAt gaussMap (-(x ^ 2)⁻¹) x := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ a j := fun j h1 h2 ↦ by
    have : j = 1 := by omega
    subst this; exact ha
  have hxpos : 0 < x := (openCylinder_subset_Ioo_zero_one ha1 hx).1
  have hev : gaussMap =ᶠ[𝓝 x] fun y : ℝ ↦ y⁻¹ - (a 1 : ℝ) :=
    Filter.eventuallyEq_of_mem ((isOpen_openCylinder a 1).mem_nhds hx) fun y hy ↦
      gaussMap_eq_inv_sub_of_mem_openCylinder ha hy
  exact ((hasDerivAt_inv hxpos.ne').sub_const (a 1 : ℝ)).congr_of_eventuallyEq hev

/-- Exact derivative `deriv gaussMap x = -(x ^ 2)⁻¹` for `x ∈ openCylinder a 1` (`1 ≤ a 1`). -/
theorem deriv_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {x : ℝ} (ha : 1 ≤ a 1)
    (hx : x ∈ openCylinder a 1) : deriv gaussMap x = -(x ^ 2)⁻¹ :=
  (hasDerivAt_gaussMap_of_mem_openCylinder ha hx).deriv

/-- Exact absolute derivative `|deriv gaussMap x| = (x ^ 2)⁻¹` on `openCylinder a 1`. -/
theorem abs_deriv_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {x : ℝ} (ha : 1 ≤ a 1)
    (hx : x ∈ openCylinder a 1) : |deriv gaussMap x| = (x ^ 2)⁻¹ := by
  rw [deriv_gaussMap_of_mem_openCylinder ha hx, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x))]

/-- Logarithmic derivative `Real.log |deriv gaussMap x| = -2 * Real.log x` on `openCylinder a 1`. -/
theorem log_abs_deriv_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {x : ℝ} (ha : 1 ≤ a 1)
    (hx : x ∈ openCylinder a 1) : Real.log |deriv gaussMap x| = -2 * Real.log x := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ a j := fun j h1 h2 ↦ by
    have : j = 1 := by omega
    subst this; exact ha
  have hxpos : 0 < x := (openCylinder_subset_Ioo_zero_one ha1 hx).1
  rw [abs_deriv_gaussMap_of_mem_openCylinder ha hx, Real.log_inv, Real.log_pow]
  push_cast; ring

private lemma mem_openCylinder_cfDigit_one_of_irrational {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) : 1 ≤ cfDigit x 1 ∧ x ∈ openCylinder (cfDigit x) 1 := by
  have hxIco : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hd1 : 1 ≤ cfDigit x 1 := (irrational_iff_forall_one_le_cfDigit hxIco).mp hirr 1 le_rfl
  have ha1 : ∀ j, 1 ≤ j → j ≤ 1 → 1 ≤ cfDigit x j := fun j h1 h2 ↦ by
    have : j = 1 := by omega
    subst this; exact hd1
  refine ⟨hd1, (mem_openCylinder_iff_of_irrational hxIco hirr ha1).mpr fun k hk1 hk2 ↦ ?_⟩
  have : k = 1 := by omega
  subst this; rfl

/-- **Differentiability of `gaussMap` at irrationals in `(0, 1)`**:
`HasDerivAt gaussMap (-(x ^ 2)⁻¹) x`. -/
theorem hasDerivAt_gaussMap_of_irrational {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) : HasDerivAt gaussMap (-(x ^ 2)⁻¹) x := by
  obtain ⟨hd1, hmem⟩ := mem_openCylinder_cfDigit_one_of_irrational hx hirr
  exact hasDerivAt_gaussMap_of_mem_openCylinder hd1 hmem

/-- Logarithmic derivative `Real.log |deriv gaussMap x| = -2 * Real.log x` for irrational
`x ∈ (0, 1)`. -/
theorem log_abs_deriv_gaussMap_of_irrational {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) : Real.log |deriv gaussMap x| = -2 * Real.log x := by
  obtain ⟨hd1, hmem⟩ := mem_openCylinder_cfDigit_one_of_irrational hx hirr
  exact log_abs_deriv_gaussMap_of_mem_openCylinder hd1 hmem

/-- Right-inverse identity `gaussMap^[n] (cylinderParamEval a n t) = t` for `t ∈ (0, 1)`. -/
theorem iterate_gaussMap_cylinderParamEval {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gaussMap^[n] (cylinderParamEval a n t) = t :=
  (cfDigit_eq_of_cylinderParamEval ha ht.1.le ht.2 (Or.inr (Or.inl ht.1))).1

/-- Partial-iterate shift identity on `cylinderParamEval`: for `j ≤ n` and `t ∈ (0, 1)`,
`gaussMap^[j] (cylinderParamEval a n t) = cylinderParamEval (fun i ↦ a (j + i)) (n - j) t`. -/
theorem iterate_gaussMap_cylinderParamEval_of_le {a : ℕ → ℕ} {j n : ℕ} (hjn : j ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gaussMap^[j] (cylinderParamEval a n t) = cylinderParamEval (fun i ↦ a (j + i)) (n - j) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjn
  have hak : ∀ i, 1 ≤ i → i ≤ k → 1 ≤ a (j + i) := fun i h1 h2 ↦ ha (j + i) (by omega) (by omega)
  have haj : ∀ i, 1 ≤ i → i ≤ j → 1 ≤ a i := fun i h1 h2 ↦ ha i h1 (by omega)
  rw [Nat.add_sub_cancel_left, cylinderParamEval_add ha ht.1.le]
  exact iterate_gaussMap_cylinderParamEval haj (cylinderParamEval_mem_Ioo hak ht)

/-- For `x ∈ openCylinder a n`, `gaussMap^[n] x ∈ Ioo 0 1`. -/
theorem iterate_gaussMap_mem_Ioo_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    gaussMap^[n] x ∈ Ioo (0 : ℝ) 1 := by
  rw [openCylinder_eq_image ha] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rwa [iterate_gaussMap_cylinderParamEval ha ht]

/-- Left-inverse identity on `openCylinder a n`: `cylinderParamEval a n (gaussMap^[n] x) = x`. -/
theorem cylinderParamEval_iterate_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    cylinderParamEval a n (gaussMap^[n] x) = x := by
  rw [openCylinder_eq_image ha] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [iterate_gaussMap_cylinderParamEval ha ht]

/-- Exact image `gaussMap^[n] '' openCylinder a n = Ioo 0 1`. -/
theorem image_iterate_gaussMap_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    gaussMap^[n] '' openCylinder a n = Ioo (0 : ℝ) 1 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx
  · intro hy
    exact ⟨cylinderParamEval a n y, cylinderParamEval_mem_openCylinder ha hy,
      iterate_gaussMap_cylinderParamEval ha hy⟩

/-- Bijection `BijOn (gaussMap^[n]) (openCylinder a n) (Ioo 0 1)` with inverse
`cylinderParamEval a n`. -/
theorem bijOn_iterate_gaussMap_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    BijOn (gaussMap^[n]) (openCylinder a n) (Ioo (0 : ℝ) 1) := by
  refine ⟨fun _ hx ↦ iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx,
    fun x hx y hy hxy ↦ ?_, (image_iterate_gaussMap_openCylinder ha).superset⟩
  have h1 := cylinderParamEval_iterate_gaussMap_of_mem_openCylinder ha hx
  have h2 := cylinderParamEval_iterate_gaussMap_of_mem_openCylinder ha hy
  rw [← h1, ← h2, hxy]

/-- For `j ≤ n` and `x ∈ openCylinder a n`,
`gaussMap^[j] x ∈ openCylinder (fun i ↦ a (j + i)) (n - j)`. -/
theorem iterate_gaussMap_mem_openCylinder_of_le {a : ℕ → ℕ} {j n : ℕ} (hjn : j ≤ n) {x : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) (hx : x ∈ openCylinder a n) :
    gaussMap^[j] x ∈ openCylinder (fun i ↦ a (j + i)) (n - j) := by
  rw [openCylinder_eq_image ha] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [iterate_gaussMap_cylinderParamEval_of_le hjn ha ht]
  exact cylinderParamEval_mem_openCylinder (fun i h1 h2 ↦ ha (j + i) (by omega) (by omega)) ht

/-- Exact shifted image
`gaussMap^[j] '' openCylinder a n = openCylinder (fun i ↦ a (j + i)) (n - j)` for `j ≤ n`. -/
theorem image_iterate_gaussMap_openCylinder_of_le {a : ℕ → ℕ} {j n : ℕ} (hjn : j ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) :
    gaussMap^[j] '' openCylinder a n = openCylinder (fun i ↦ a (j + i)) (n - j) := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact iterate_gaussMap_mem_openCylinder_of_le hjn ha hx
  · intro hy
    have haj : ∀ i, 1 ≤ i → i ≤ n - j → 1 ≤ a (j + i) :=
      fun i h1 h2 ↦ ha (j + i) (by omega) (by omega)
    rw [openCylinder_eq_image haj] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨cylinderParamEval a n t, cylinderParamEval_mem_openCylinder ha ht,
      iterate_gaussMap_cylinderParamEval_of_le hjn ha ht⟩

/-- For `j < n` and `x ∈ openCylinder a n`,
`gaussMap^[j] x ∈ openCylinder (fun i ↦ a (j + i)) 1`. -/
theorem iterate_gaussMap_mem_openCylinder_one_of_lt {a : ℕ → ℕ} {j n : ℕ} (hjn : j < n) {x : ℝ}
    (ha : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i) (hx : x ∈ openCylinder a n) :
    gaussMap^[j] x ∈ openCylinder (fun i ↦ a (j + i)) 1 :=
  openCylinder_mono_subset (Nat.le_sub_of_add_le' hjn)
    (fun i h1 h2 ↦ ha (j + i) (by omega) (by omega))
    (iterate_gaussMap_mem_openCylinder_of_le hjn.le ha hx)

/-- Explicit Möbius fractional formula for `gaussMap^[n] x` on `openCylinder a n`:
`gaussMap^[n] x = (p_n - q_n x) / (q_{n-1} x - p_{n-1})`. -/
theorem iterate_gaussMap_eq_div_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    gaussMap^[n] x = ((cfNumSeqInt 0 a n : ℝ) - (cfDenSeq a n : ℝ) * x) /
      ((cfDenPrev a n : ℝ) * x - (cfNumZeroPrev a n : ℝ)) := by
  have ht := iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx
  have hinv := cylinderParamEval_iterate_gaussMap_of_mem_openCylinder ha hx
  have hden_pos : 0 < (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) :=
    cylinderParamEval_den_pos_local ha ht.1.le
  rw [cylinderParamEval_def] at hinv
  have hmul : ((cfNumSeqInt 0 a n : ℝ) + gaussMap^[n] x * (cfNumZeroPrev a n : ℝ)) =
      x * ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) :=
    (div_eq_iff hden_pos.ne').mp hinv
  have hden_ne : (cfDenPrev a n : ℝ) * x - (cfNumZeroPrev a n : ℝ) ≠ 0 := by
    intro h0
    have hc := cassini_real_local a n
    have hzero : (-1 : ℝ) ^ n = 0 := by
      linear_combination -hc -
        ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) * h0 -
        (cfDenPrev a n : ℝ) * hmul
    exact pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) hzero
  rw [eq_div_iff hden_ne]
  linarith

/-- **Iterated derivative of the Gauss map on an open cylinder**:
for `1 ≤ a j` (`1 ≤ j ≤ n`) and `x ∈ openCylinder a n`,
`HasDerivAt (gaussMap^[n]) ((-1) ^ n * (q_n + T^n(x) * q_{n-1}) ^ 2) x`. -/
theorem hasDerivAt_iterate_gaussMap_of_mem_openCylinder :
    ∀ {n : ℕ} {a : ℕ → ℕ} {x : ℝ}, (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      x ∈ openCylinder a n →
      HasDerivAt (gaussMap^[n])
        ((-1 : ℝ) ^ n * ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) ^ 2) x
  | 0, a, x, _, _ => by simpa using hasDerivAt_id x
  | n + 1, a, x, ha, hx => by
    have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ha1 : 1 ≤ a (n + 1) := ha (n + 1) (by omega) le_rfl
    have hxn : x ∈ openCylinder a n := openCylinder_succ_subset ha hx
    have ih := hasDerivAt_iterate_gaussMap_of_mem_openCylinder han hxn
    have hy_mem : gaussMap^[n] x ∈ openCylinder (fun i ↦ a (n + i)) 1 :=
      iterate_gaussMap_mem_openCylinder_one_of_lt (Nat.lt_succ_self n) ha hx
    have hgm := hasDerivAt_gaussMap_of_mem_openCylinder (a := fun i ↦ a (n + i))
      (by simpa using ha1) hy_mem
    have hcomp := hgm.comp x ih
    have hiter_eq : (gaussMap ∘ (gaussMap^[n] : ℝ → ℝ)) = gaussMap^[n + 1] := by
      ext z; exact (Function.iterate_succ_apply' gaussMap n z).symm
    rw [hiter_eq] at hcomp
    set t : ℝ := gaussMap^[n + 1] x
    have ht : t ∈ Ioo (0 : ℝ) 1 := iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx
    have hpos : 0 < (a (n + 1) : ℝ) + t := by
      have : (1 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha1
      linarith [ht.1]
    have hy_eq : gaussMap^[n] x = ((a (n + 1) : ℝ) + t)⁻¹ := by
      have hsub := iterate_gaussMap_cylinderParamEval_of_le (j := n) (n := n + 1)
        (Nat.le_succ n) ha ht
      rw [cylinderParamEval_iterate_gaussMap_of_mem_openCylinder ha hx, Nat.add_sub_cancel_left,
        cylinderParamEval_one, gaussBranch_eq_inv] at hsub
      simpa using hsub
    have hval : -((gaussMap^[n] x) ^ 2)⁻¹ * ((-1 : ℝ) ^ n *
        ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) ^ 2) =
        (-1 : ℝ) ^ (n + 1) * ((cfDenSeq a (n + 1) : ℝ) + t * (cfDenPrev a (n + 1) : ℝ)) ^ 2 := by
      rw [hy_eq, inv_pow, inv_inv, cfDenSeq_succ_eq_mul_add_prev, cfDenPrev_succ, pow_succ]
      push_cast
      have hne : (a (n + 1) : ℝ) + t ≠ 0 := hpos.ne'
      field_simp [hne]; ring
    rwa [hval] at hcomp

/-- Exact iterated derivative value on `openCylinder a n`:
`deriv (gaussMap^[n]) x = (-1) ^ n * (q_n + T^n(x) * q_{n-1}) ^ 2`. -/
theorem deriv_iterate_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    deriv (gaussMap^[n]) x =
      (-1 : ℝ) ^ n * ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) ^ 2 :=
  (hasDerivAt_iterate_gaussMap_of_mem_openCylinder ha hx).deriv

/-- Exact absolute iterated derivative on `openCylinder a n`:
`|deriv (gaussMap^[n]) x| = (q_n + T^n(x) * q_{n-1}) ^ 2`. -/
theorem abs_deriv_iterate_gaussMap_of_mem_openCylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    |deriv (gaussMap^[n]) x| =
      ((cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ)) ^ 2 := by
  rw [deriv_iterate_gaussMap_of_mem_openCylinder ha hx, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (sq_nonneg _)]

private lemma abs_deriv_iterate_gaussMap_pos {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    0 < |deriv (gaussMap^[n]) x| := by
  rw [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha hx]
  exact sq_pos_of_pos (cylinderParamEval_den_pos_local ha
    (iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx).1.le)

/-- Multiplicative chain-rule product for `deriv (gaussMap^[n]) x` on `openCylinder a n`. -/
theorem deriv_iterate_gaussMap_eq_prod :
    ∀ {n : ℕ} {a : ℕ → ℕ} {x : ℝ}, (∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) →
      x ∈ openCylinder a n →
      deriv (gaussMap^[n]) x = ∏ j ∈ Finset.range n, deriv gaussMap (gaussMap^[j] x)
  | 0, a, x, _, _ => by simp
  | n + 1, a, x, ha, hx => by
    have han : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
    have ih := deriv_iterate_gaussMap_eq_prod han (openCylinder_succ_subset ha hx)
    have hxn := hasDerivAt_iterate_gaussMap_of_mem_openCylinder han (openCylinder_succ_subset ha hx)
    have hym := iterate_gaussMap_mem_openCylinder_one_of_lt (Nat.lt_succ_self n) ha hx
    have hgm := hasDerivAt_gaussMap_of_mem_openCylinder
      (a := fun i ↦ a (n + i)) (by simpa using ha (n + 1) (by omega) le_rfl) hym
    have hcomp := (hgm.comp x hxn).deriv
    have hiter_eq : (gaussMap ∘ (gaussMap^[n] : ℝ → ℝ)) = gaussMap^[n + 1] := by
      ext z; exact (Function.iterate_succ_apply' gaussMap n z).symm
    rw [hiter_eq, ← hgm.deriv, ← hxn.deriv] at hcomp
    rw [hcomp, ih, Finset.prod_range_succ, mul_comm]

/-- **Birkhoff cocycle identity** (derivative sum form):
`Real.log |deriv (gaussMap^[n]) x| =`
`∑ j ∈ Finset.range n, Real.log |deriv gaussMap (gaussMap^[j] x)|`. -/
theorem log_abs_deriv_iterate_gaussMap_eq_sum {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    Real.log |deriv (gaussMap^[n]) x| =
      ∑ j ∈ Finset.range n, Real.log |deriv gaussMap (gaussMap^[j] x)| := by
  rw [deriv_iterate_gaussMap_eq_prod ha hx, Finset.abs_prod]
  refine Real.log_prod fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have ha1 : 1 ≤ (fun i ↦ a (j + i)) 1 := by simpa using ha (j + 1) (by omega) hjn
  have hjmem := iterate_gaussMap_mem_openCylinder_one_of_lt hjn ha hx
  have hjpos : 0 < gaussMap^[j] x := (openCylinder_subset_Ioo_zero_one
    (fun i h1 h2 ↦ by simpa [show i = 1 by omega] using ha (j + 1) (by omega) hjn) hjmem).1
  rw [abs_deriv_gaussMap_of_mem_openCylinder ha1 hjmem]
  exact (inv_pos.mpr (sq_pos_of_pos hjpos)).ne'

/-- Explicit Birkhoff cocycle log-coordinate identity:
`Real.log |deriv (gaussMap^[n]) x| = -2 * ∑ j ∈ Finset.range n, Real.log (gaussMap^[j] x)`. -/
theorem log_abs_deriv_iterate_gaussMap_eq_neg_two_mul_sum {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    Real.log |deriv (gaussMap^[n]) x| =
      -2 * ∑ j ∈ Finset.range n, Real.log (gaussMap^[j] x) := by
  rw [log_abs_deriv_iterate_gaussMap_eq_sum ha hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  exact log_abs_deriv_gaussMap_of_mem_openCylinder (by simpa using ha (j + 1) (by omega) hjn)
    (iterate_gaussMap_mem_openCylinder_one_of_lt hjn ha hx)

/-- **Birkhoff cocycle identity** in terms of `birkhoffSum`:
`Real.log |deriv (gaussMap^[n]) x| =`
`birkhoffSum gaussMap (fun y ↦ Real.log |deriv gaussMap y|) n x`. -/
theorem log_abs_deriv_iterate_gaussMap_eq_birkhoffSum {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    Real.log |deriv (gaussMap^[n]) x| =
      birkhoffSum gaussMap (fun y ↦ Real.log |deriv gaussMap y|) n x :=
  log_abs_deriv_iterate_gaussMap_eq_sum ha hx

end IterateDynamics

/-! ### Bounded Distortion and Derivative-Length Bounds -/

section BoundedDistortion

/-- Lower bound `q_n ^ 2 ≤ |deriv (gaussMap^[n]) x|` on `openCylinder a n` (valid for all `n`). -/
theorem sq_cfDenSeq_le_abs_deriv_iterate_gaussMap {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    (cfDenSeq a n : ℝ) ^ 2 ≤ |deriv (gaussMap^[n]) x| := by
  rw [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha hx]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have ht : 0 ≤ gaussMap^[n] x := (iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx).1.le
  have hle : (cfDenSeq a n : ℝ) ≤ (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg ht (Nat.cast_nonneg _))
  nlinarith

/-- Strict lower bound `q_n ^ 2 < |deriv (gaussMap^[n]) x|` on `openCylinder a n` for `1 ≤ n`. -/
theorem sq_cfDenSeq_lt_abs_deriv_iterate_gaussMap {a : ℕ → ℕ} {n : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    (cfDenSeq a n : ℝ) ^ 2 < |deriv (gaussMap^[n]) x| := by
  rw [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha hx]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) < cfDenPrev a n := cfDenPrev_real_pos hn ha
  have ht : 0 < gaussMap^[n] x := (iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx).1
  have hlt : (cfDenSeq a n : ℝ) < (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) :=
    lt_add_of_pos_right _ (mul_pos ht hqp)
  nlinarith

/-- Upper bound `|deriv (gaussMap^[n]) x| ≤ (q_n + q_{n-1}) ^ 2` on `openCylinder a n`
(valid for all `n`). -/
theorem abs_deriv_iterate_gaussMap_le_sq_add {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    |deriv (gaussMap^[n]) x| ≤ ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 := by
  rw [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha hx]
  have ht := iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hle : (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) ≤
      (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ) := by nlinarith [ht.2]
  have hpos : 0 ≤ (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) :=
    (cylinderParamEval_den_pos_local ha ht.1.le).le
  nlinarith

/-- Strict upper bound `|deriv (gaussMap^[n]) x| < (q_n + q_{n-1}) ^ 2` on `openCylinder a n`
for `1 ≤ n`. -/
theorem abs_deriv_iterate_gaussMap_lt_sq_add {a : ℕ → ℕ} {n : ℕ} {x : ℝ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    |deriv (gaussMap^[n]) x| < ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 := by
  rw [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha hx]
  have ht := iterate_gaussMap_mem_Ioo_of_mem_openCylinder ha hx
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) < cfDenPrev a n := cfDenPrev_real_pos hn ha
  have hlt : (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) <
      (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ) := by nlinarith [ht.2]
  have hpos : 0 ≤ (cfDenSeq a n : ℝ) + gaussMap^[n] x * (cfDenPrev a n : ℝ) :=
    (cylinderParamEval_den_pos_local ha ht.1.le).le
  nlinarith

/-- Universal quadratic bound `|deriv (gaussMap^[n]) x| ≤ 4 * q_n ^ 2` on `openCylinder a n`. -/
theorem abs_deriv_iterate_gaussMap_le_four_mul_sq {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    |deriv (gaussMap^[n]) x| ≤ 4 * (cfDenSeq a n : ℝ) ^ 2 := by
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (cfDenPrev a n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast cfDenPrev_le_cfDenSeq ha
  exact (abs_deriv_iterate_gaussMap_le_sq_add ha hx).trans
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)])

/-- Exact infimum of `|deriv (gaussMap^[n])|` on `openCylinder a n` equals `q_n ^ 2`. -/
theorem sInf_abs_deriv_iterate_gaussMap_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    sInf ((fun x ↦ |deriv (gaussMap^[n]) x|) '' openCylinder a n) = (cfDenSeq a n : ℝ) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := openCylinder_nonempty ha
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact sq_cfDenSeq_le_abs_deriv_iterate_gaussMap ha hx
  · intro y hy
    have htend : Tendsto (fun k : ℕ ↦
        ((cfDenSeq a n : ℝ) + (1 / ((k : ℝ) + 2)) * (cfDenPrev a n : ℝ)) ^ 2)
        atTop (𝓝 ((cfDenSeq a n : ℝ) ^ 2)) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add (hdiv.mul_const (cfDenPrev a n : ℝ))).pow 2
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_lt_nhds hy)).exists
    have htk : (1 / ((k : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    refine ⟨|deriv (gaussMap^[n]) (cylinderParamEval a n (1 / ((k : ℝ) + 2)))|,
      ⟨_, cylinderParamEval_mem_openCylinder ha htk, rfl⟩, ?_⟩
    rwa [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha
        (cylinderParamEval_mem_openCylinder ha htk),
      iterate_gaussMap_cylinderParamEval ha htk]

/-- Exact supremum of `|deriv (gaussMap^[n])|` on `openCylinder a n` equals
`(q_n + q_{n-1}) ^ 2`. -/
theorem sSup_abs_deriv_iterate_gaussMap_openCylinder {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    sSup ((fun x ↦ |deriv (gaussMap^[n]) x|) '' openCylinder a n) =
      ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := openCylinder_nonempty ha
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩; exact abs_deriv_iterate_gaussMap_le_sq_add ha hx
  · intro y hy
    have htend : Tendsto (fun k : ℕ ↦
        ((cfDenSeq a n : ℝ) + (1 - 1 / ((k : ℝ) + 2)) * (cfDenPrev a n : ℝ)) ^ 2)
        atTop (𝓝 (((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2)) := by
      have hdiv : Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using (tendsto_const_nhds.add (hdiv.mul_const (cfDenPrev a n : ℝ))).pow 2
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_nhds hy)).exists
    have htk : (1 - 1 / ((k : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := by
      have hlt : 1 / ((k : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact ⟨sub_pos.mpr hlt, sub_lt_self 1 (by positivity)⟩
    refine ⟨|deriv (gaussMap^[n]) (cylinderParamEval a n (1 - 1 / ((k : ℝ) + 2)))|,
      ⟨_, cylinderParamEval_mem_openCylinder ha htk, rfl⟩, ?_⟩
    rwa [abs_deriv_iterate_gaussMap_of_mem_openCylinder ha
        (cylinderParamEval_mem_openCylinder ha htk),
      iterate_gaussMap_cylinderParamEval ha htk]

/-- **Bounded distortion (ratio form)**: for any `x, y ∈ openCylinder a n`,
`|deriv (gaussMap^[n]) x| / |deriv (gaussMap^[n]) y| ≤ 4`. -/
theorem abs_deriv_iterate_gaussMap_div_le_four {a : ℕ → ℕ} {n : ℕ} {x y : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hx : x ∈ openCylinder a n) (hy : y ∈ openCylinder a n) :
    |deriv (gaussMap^[n]) x| / |deriv (gaussMap^[n]) y| ≤ 4 := by
  have hy_pos : 0 < |deriv (gaussMap^[n]) y| := abs_deriv_iterate_gaussMap_pos ha hy
  have hlo := sq_cfDenSeq_le_abs_deriv_iterate_gaussMap ha hy
  have hhi := abs_deriv_iterate_gaussMap_le_four_mul_sq ha hx
  rw [div_le_iff₀ hy_pos]; nlinarith

/-- **Bounded distortion (logarithmic form)**: for any `x, y ∈ openCylinder a n`,
`|Real.log |deriv (gaussMap^[n]) x| - Real.log |deriv (gaussMap^[n]) y|| ≤ Real.log 4`. -/
theorem abs_log_abs_deriv_iterate_gaussMap_sub_le {a : ℕ → ℕ} {n : ℕ} {x y : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j)
    (hx : x ∈ openCylinder a n) (hy : y ∈ openCylinder a n) :
    |Real.log (|deriv (gaussMap^[n]) x|) - Real.log (|deriv (gaussMap^[n]) y|)| ≤ Real.log 4 := by
  have hx_pos : 0 < |deriv (gaussMap^[n]) x| := abs_deriv_iterate_gaussMap_pos ha hx
  have hy_pos : 0 < |deriv (gaussMap^[n]) y| := abs_deriv_iterate_gaussMap_pos ha hy
  have hxy := abs_deriv_iterate_gaussMap_div_le_four ha hx hy
  have hyx := abs_deriv_iterate_gaussMap_div_le_four ha hy hx
  have hinv_le : (4 : ℝ)⁻¹ ≤ |deriv (gaussMap^[n]) x| / |deriv (gaussMap^[n]) y| := by
    rw [div_le_iff₀ hx_pos] at hyx
    rw [le_div_iff₀ hy_pos, inv_mul_eq_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]; linarith
  rw [← Real.log_div hx_pos.ne' hy_pos.ne', abs_le]
  refine ⟨?_, Real.log_le_log (div_pos hx_pos hy_pos) hxy⟩
  rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) hinv_le

/-- Pointwise derivative-length lower bound:
`(|deriv (gaussMap^[n]) x|)⁻¹ ≤ 2 * Metric.diam (cylinder a n)` on `openCylinder a n`. -/
theorem inv_abs_deriv_le_two_mul_diam_cylinder {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    (|deriv (gaussMap^[n]) x|)⁻¹ ≤ 2 * Metric.diam (cylinder a n) := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (cfDenPrev a n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast cfDenPrev_le_cfDenSeq ha
  have hxpos : 0 < |deriv (gaussMap^[n]) x| := abs_deriv_iterate_gaussMap_pos ha hx
  have hsq := sq_cfDenSeq_le_abs_deriv_iterate_gaussMap ha hx
  have hden : 0 < (cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)]
  rw [← one_div, mul_one_div, div_le_div_iff₀ hxpos hden]; nlinarith

/-- Pointwise derivative-length upper bound:
`Metric.diam (cylinder a n) ≤ 2 * (|deriv (gaussMap^[n]) x|)⁻¹` on `openCylinder a n`. -/
theorem diam_cylinder_le_two_mul_inv_abs_deriv {a : ℕ → ℕ} {n : ℕ} {x : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hx : x ∈ openCylinder a n) :
    Metric.diam (cylinder a n) ≤ 2 * (|deriv (gaussMap^[n]) x|)⁻¹ := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (cfDenPrev a n : ℝ) ≤ cfDenSeq a n := by exact_mod_cast cfDenPrev_le_cfDenSeq ha
  have hxpos : 0 < |deriv (gaussMap^[n]) x| := abs_deriv_iterate_gaussMap_pos ha hx
  have hle := abs_deriv_iterate_gaussMap_le_sq_add ha hx
  have hden : 0 < (cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)]
  have hle2 : |deriv (gaussMap^[n]) x| ≤
      2 * ((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) :=
    hle.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (cfDenPrev a n)])
  rw [← one_div, mul_one_div, div_le_div_iff₀ hden hxpos]; linarith

/-- Strict lower diameter comparison `1 / (q_n + q_{n-1}) ^ 2 < Metric.diam (cylinder a n)`
for `1 ≤ n`. -/
theorem one_div_add_prev_sq_lt_diam_cylinder {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    1 / ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 < Metric.diam (cylinder a n) := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) < cfDenPrev a n := cfDenPrev_real_pos hn ha
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Strict upper diameter comparison `Metric.diam (cylinder a n) < 1 / q_n ^ 2` for `1 ≤ n`. -/
theorem diam_cylinder_lt_one_div_sq {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    Metric.diam (cylinder a n) < 1 / (cfDenSeq a n : ℝ) ^ 2 := by
  rw [diam_cylinder ha]
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) < cfDenPrev a n := cfDenPrev_real_pos hn ha
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hq) (by nlinarith)

/-- If `0 < M` upper-bounds `|deriv (gaussMap^[n]) x|` on `openCylinder a n`, then
`1 / M ≤ Metric.diam (cylinder a n)`. -/
theorem inv_le_diam_cylinder_of_abs_deriv_le {a : ℕ → ℕ} {n : ℕ} {M : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 0 < M)
    (hle : ∀ x ∈ openCylinder a n, |deriv (gaussMap^[n]) x| ≤ M) :
    1 / M ≤ Metric.diam (cylinder a n) := by
  obtain ⟨x₀, hx₀⟩ := openCylinder_nonempty ha
  have hsup : ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 ≤ M := by
    rw [← sSup_abs_deriv_iterate_gaussMap_openCylinder ha]
    refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx
  have hq : (0 : ℝ) < cfDenSeq a n := cfDenSeq_real_pos ha
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hprod : (cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ≤ M := by
    have : (cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ≤
        ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)) ^ 2 := by nlinarith
    exact this.trans hsup
  rw [diam_cylinder ha, div_le_div_iff₀ hM (by positivity)]
  linarith

/-- Endpoint-difference form of `inv_le_diam_cylinder_of_abs_deriv_le`:
`1 / M ≤ cylinderRight a n - cylinderLeft a n`. -/
theorem inv_le_cylinderRight_sub_cylinderLeft_of_abs_deriv_le {a : ℕ → ℕ} {n : ℕ} {M : ℝ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 0 < M)
    (hle : ∀ x ∈ openCylinder a n, |deriv (gaussMap^[n]) x| ≤ M) :
    1 / M ≤ cylinderRight a n - cylinderLeft a n := by
  rw [cylinderRight_sub_cylinderLeft ha, ← diam_cylinder ha]
  exact inv_le_diam_cylinder_of_abs_deriv_le ha hM hle

end BoundedDistortion

/-! ### Two-Step Interior Nesting, Closure Separation, and Ball Covering -/

section InteriorNestingAndCovering

/-- **Two-step interior nesting**: if `m + 2 ≤ n` and `1 ≤ a j` for `1 ≤ j ≤ n`, then
`closedCylinder a n ⊆ openCylinder a m`. -/
theorem closedCylinder_subset_openCylinder_of_add_two_le {a : ℕ → ℕ} {m n : ℕ}
    (hmn : m + 2 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    closedCylinder a n ⊆ openCylinder a m := by
  refine (closedCylinder_mono_subset hmn ha).trans fun x hx ↦ ?_
  have ha2 : ∀ j, 1 ≤ j → j ≤ m + 2 → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  have ham : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j := fun j h1 h2 ↦ ha j h1 (by omega)
  have hat : ∀ j, 1 ≤ j → j ≤ 2 → 1 ≤ a (m + j) :=
    fun j h1 h2 ↦ ha (m + j) (by omega) (by omega)
  rw [closedCylinder_eq_image ha2] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [cylinderParamEval_add ha2 ht.1, openCylinder_eq_image ham]
  refine ⟨cylinderParamEval (fun i ↦ a (m + i)) 2 t, ?_, rfl⟩
  exact closedCylinder_subset_Ioo_zero_one_of_two_le le_rfl hat
    (by rw [closedCylinder_eq_image hat]; exact ⟨t, ht, rfl⟩)

/-- **Two-step closure separation**: if `m + 2 ≤ n` and prefixes `(a 1, …, a m)` and
`(b 1, …, b m)` differ at some `1 ≤ j ≤ m`, then `closedCylinder a m` and `closedCylinder b n`
are disjoint. -/
theorem disjoint_closedCylinder_of_exists_le_ne_of_add_two_le {a b : ℕ → ℕ} {m n : ℕ}
    (hmn : m + 2 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j)
    (hb : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ b j) (hne : ∃ j, 1 ≤ j ∧ j ≤ m ∧ a j ≠ b j) :
    Disjoint (closedCylinder a m) (closedCylinder b n) := by
  have hbm : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ b j := fun j h1 h2 ↦ hb j h1 (by omega)
  have hdisj : Disjoint (cylinder a m) (openCylinder b m) :=
    (disjoint_cylinder_of_exists_ne ha hbm hne).mono_right (openCylinder_subset_cylinder b m)
  have hcl : Disjoint (closedCylinder a m) (openCylinder b m) := by
    rw [← closure_cylinder ha]
    exact hdisj.closure_left (isOpen_openCylinder b m)
  exact hcl.mono_right (closedCylinder_subset_openCylinder_of_add_two_le hmn hb)

/-- Every fundamental cylinder `cylinder a n` is order-connected (`Set.OrdConnected`). -/
theorem ordConnected_cylinder (a : ℕ → ℕ) (n : ℕ) : (cylinder a n).OrdConnected := by
  rw [cylinder_def]; split_ifs
  · exact ordConnected_Ico
  · exact ordConnected_Ioc

/-- Every fundamental cylinder `cylinder a n` is bounded (`Bornology.IsBounded`). -/
theorem isBounded_cylinder (a : ℕ → ℕ) (n : ℕ) : Bornology.IsBounded (cylinder a n) := by
  rw [cylinder_def]; split_ifs
  · exact Metric.isBounded_Ico _ _
  · exact Metric.isBounded_Ioc _ _

private lemma Ioo_sInf_sSup_subset_of_ordConnected {J : Set ℝ} (hord : J.OrdConnected)
    (hne : J.Nonempty) : Ioo (sInf J) (sSup J) ⊆ J := fun y hy ↦ by
  obtain ⟨u, hu, huy⟩ := exists_lt_of_csInf_lt hne hy.1
  obtain ⟨v, hv, hyv⟩ := exists_lt_of_lt_csSup hne hy.2
  exact hord.out hu hv ⟨huy.le, hyv.le⟩

private lemma diam_le_sSup_sub_sInf {J : Set ℝ} (hne : J.Nonempty) (hbdd : Bornology.IsBounded J) :
    Metric.diam J ≤ sSup J - sInf J := by
  have hsub : J ⊆ Icc (sInf J) (sSup J) := subset_Icc_csInf_csSup hbdd.bddBelow hbdd.bddAbove
  obtain ⟨y, hy⟩ := hne
  have hle : sInf J ≤ sSup J := (csInf_le hbdd.bddBelow hy).trans (le_csSup hbdd.bddAbove hy)
  exact (Metric.diam_mono hsub (Metric.isBounded_Icc _ _)).trans_eq (Real.diam_Icc hle)

/-- **Ball covering bound for disjoint intervals**: given a finite pairwise disjoint family `J`
of bounded order-connected subsets of `ℝ` with `Metric.diam (J i) ≥ L > 0` for all `i ∈ s`, at
most `4` indices `i ∈ s` satisfy `(J i ∩ Metric.ball x r).Nonempty` whenever `r ≤ L`. -/
theorem card_filter_inter_ball_le_four {α : Type*} (s : Finset α) (J : α → Set ℝ)
    {L r : ℝ} (hL : 0 < L) (hr : r ≤ L) (x : ℝ)
    (hdisj : (s : Set α).PairwiseDisjoint J)
    (hord : ∀ i ∈ s, (J i).OrdConnected)
    (hbdd : ∀ i ∈ s, Bornology.IsBounded (J i))
    (hdiam : ∀ i ∈ s, L ≤ Metric.diam (J i))
    [DecidablePred fun i ↦ (J i ∩ Metric.ball x r).Nonempty] :
    (s.filter fun i ↦ (J i ∩ Metric.ball x r).Nonempty).card ≤ 4 := by
  let F := s.filter fun i ↦ (J i ∩ Metric.ball x r).Nonempty
  classical
  let Fin := F.filter fun i ↦ J i ⊆ Metric.ball x r
  let Fbd := F.filter fun i ↦ ¬ (J i ⊆ Metric.ball x r)
  have hsplit : Fin.card + Fbd.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) fun i ↦ J i ⊆ Metric.ball x r
  have mem_s_Fbd : ∀ {i}, i ∈ Fbd → i ∈ s :=
    fun hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have mem_s_Fin : ∀ {i}, i ∈ Fin → i ∈ s :=
    fun hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hbd : Fbd.card ≤ 2 := by
    let FL := Fbd.filter fun i ↦ x - r ∈ J i
    let FR := Fbd.filter fun i ↦ x + r ∈ J i
    have hcov : Fbd ⊆ FL ∪ FR := fun i hi ↦ by
      have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
      have hiNot : ¬ (J i ⊆ Metric.ball x r) := (Finset.mem_filter.mp hi).2
      have his : i ∈ s := (Finset.mem_filter.mp hiF).1
      obtain ⟨u, huJ, huB⟩ := (Finset.mem_filter.mp hiF).2
      obtain ⟨v, hvJ, hvB⟩ := Set.not_subset.mp hiNot
      rw [Real.ball_eq_Ioo, mem_Ioo] at huB hvB
      rw [Finset.mem_union]
      by_cases hvL : v ≤ x - r
      · left; exact Finset.mem_filter.mpr ⟨hi, (hord i his).out hvJ huJ ⟨hvL, huB.1.le⟩⟩
      · right
        have hvR : x + r ≤ v := by
          have : x - r < v := not_le.mp hvL
          exact not_lt.mp fun hlt ↦ hvB ⟨this, hlt⟩
        exact Finset.mem_filter.mpr ⟨hi, (hord i his).out huJ hvJ ⟨huB.2.le, hvR⟩⟩
    have card_filter_mem_le_one (z : ℝ) : (Fbd.filter fun i ↦ z ∈ J i).card ≤ 1 :=
      Finset.card_le_one.mpr fun i hi j hj ↦ by
        by_contra hne
        exact Set.disjoint_left.mp
          (hdisj (mem_s_Fbd (Finset.mem_filter.mp hi).1)
            (mem_s_Fbd (Finset.mem_filter.mp hj).1) hne)
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    calc Fbd.card ≤ (FL ∪ FR).card := Finset.card_le_card hcov
      _ ≤ FL.card + FR.card := Finset.card_union_le FL FR
      _ ≤ 1 + 1 := Nat.add_le_add (card_filter_mem_le_one (x - r)) (card_filter_mem_le_one (x + r))
  have hin : Fin.card ≤ 2 := by
    let K : α → Set ℝ := fun i ↦ Ioo (sInf (J i)) (sSup (J i))
    have hKsub : ∀ i ∈ Fin, K i ⊆ J i := fun i hi ↦ by
      have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
      have his : i ∈ s := (Finset.mem_filter.mp hiF).1
      obtain ⟨u, huJ, _⟩ := (Finset.mem_filter.mp hiF).2
      exact Ioo_sInf_sSup_subset_of_ordConnected (hord i his) ⟨u, huJ⟩
    have hKdisj : (Fin : Set α).PairwiseDisjoint K := fun i hi j hj hne ↦
      (hdisj (mem_s_Fin hi) (mem_s_Fin hj) hne).mono (hKsub i hi) (hKsub j hj)
    have hKball : (⋃ i ∈ Fin, K i) ⊆ Ioo (x - r) (x + r) := by
      refine Set.iUnion₂_subset fun i hi ↦ ?_
      have hiB : J i ⊆ Metric.ball x r := (Finset.mem_filter.mp hi).2
      rw [Real.ball_eq_Ioo] at hiB
      exact (hKsub i hi).trans hiB
    have hvol_union : ∑ i ∈ Fin, volume (K i) ≤ volume (Ioo (x - r) (x + r)) := by
      rw [← measure_biUnion_finset hKdisj fun i _ ↦ measurableSet_Ioo]
      exact measure_mono hKball
    have hL_le : ∀ i ∈ Fin, ENNReal.ofReal L ≤ volume (K i) := fun i hi ↦ by
      have hiF : i ∈ F := (Finset.mem_filter.mp hi).1
      have his : i ∈ s := (Finset.mem_filter.mp hiF).1
      obtain ⟨u, huJ, _⟩ := (Finset.mem_filter.mp hiF).2
      have hlen : L ≤ sSup (J i) - sInf (J i) :=
        (hdiam i his).trans (diam_le_sSup_sub_sInf ⟨u, huJ⟩ (hbdd i his))
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_le_ofReal hlen
    have hsum_le : (Fin.card : ENNReal) * ENNReal.ofReal L ≤ ENNReal.ofReal (2 * L) := by
      calc (Fin.card : ENNReal) * ENNReal.ofReal L
          = ∑ _ ∈ Fin, ENNReal.ofReal L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Fin, volume (K i) := Finset.sum_le_sum hL_le
        _ ≤ volume (Ioo (x - r) (x + r)) := hvol_union
        _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Ioo]; ring_nf
        _ ≤ ENNReal.ofReal (2 * L) := ENNReal.ofReal_le_ofReal (by linarith)
    have hcast : (Fin.card : ENNReal) * ENNReal.ofReal L =
        ENNReal.ofReal ((Fin.card : ℝ) * L) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hcast, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hsum_le
    have hreal : (Fin.card : ℝ) ≤ 2 := le_of_mul_le_mul_right (by linarith) hL
    exact_mod_cast hreal
  change F.card ≤ 4
  omega

/-- **Ball covering bound for pairwise disjoint continued-fraction cylinders**: given a finite
pairwise disjoint family `i ↦ cylinder (a i) (len i)` with
`L ≤ Metric.diam (cylinder (a i) (len i))` (`0 < L`) and `r ≤ L`, at most `4` indices `i ∈ s`
intersect `Metric.ball x r`. -/
theorem card_filter_cylinder_inter_ball_le_four {α : Type*} (s : Finset α)
    (a : α → ℕ → ℕ) (len : α → ℕ) {L r : ℝ} (hL : 0 < L) (hr : r ≤ L) (x : ℝ)
    (hdisj : (s : Set α).PairwiseDisjoint fun i ↦ cylinder (a i) (len i))
    (hdiam : ∀ i ∈ s, L ≤ Metric.diam (cylinder (a i) (len i)))
    [DecidablePred fun i ↦ (cylinder (a i) (len i) ∩ Metric.ball x r).Nonempty] :
    (s.filter fun i ↦ (cylinder (a i) (len i) ∩ Metric.ball x r).Nonempty).card ≤ 4 :=
  card_filter_inter_ball_le_four s (fun i ↦ cylinder (a i) (len i)) hL hr x hdisj
    (fun i _ ↦ ordConnected_cylinder (a i) (len i))
    (fun i _ ↦ isBounded_cylinder (a i) (len i)) hdiam

end InteriorNestingAndCovering

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma witness_seq_den_two :
    cfDenSeq (fun i : ℕ ↦ i + 1) 2 = 7 ∧ cfDenPrev (fun i : ℕ ↦ i + 1) 2 = 2 ∧
      cfNumSeqInt 0 (fun i : ℕ ↦ i + 1) 2 = 3 ∧ cfNumZeroPrev (fun i : ℕ ↦ i + 1) 2 = 1 := by
  have h1 : cfDenSeq (fun i : ℕ ↦ i + 1) 1 = 2 := by simp
  have h2 : cfDenSeq (fun i : ℕ ↦ i + 1) 2 = 7 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, cfDenSeq_add_two, h1, cfDenSeq_zero]
  have hp1 : cfNumSeqInt 0 (fun i : ℕ ↦ i + 1) 1 = 1 := by simp
  have hp2 : cfNumSeqInt 0 (fun i : ℕ ↦ i + 1) 2 = 3 := by
    rw [show (2 : ℕ) = 0 + 2 from rfl, cfNumSeqInt_add_two, hp1, cfNumSeqInt_zero]; norm_num
  refine ⟨h2, ?_, hp2, ?_⟩
  · rw [cfDenPrev_succ]; exact h1
  · rw [cfNumZeroPrev_succ]; exact hp1

/-- Concrete non-vacuity and sharpness witness on `a i = i + 1` (`[0; 2, 3, 4, 5, …]`):
verifies the exact `2`-nd iterate derivative at `x = 13 / 30` (`225 / 4`), bounded distortion
between `x = 13 / 30` and `y = 16 / 37`, two-step interior nesting
`closedCylinder a 4 ⊆ openCylinder a 2`, sharpness of `m + 2 ≤ n` (`1 / 2 ∈ closedCylinder 1 2`
while `1 / 2 ∉ openCylinder 1 1`), and the `≤ 4` ball covering bound for order-`1` cylinders. -/
private theorem gauss_distortion_nesting_witness :
    let a : ℕ → ℕ := fun i ↦ i + 1
    let x : ℝ := 13 / 30
    let y : ℝ := 16 / 37
    x ∈ openCylinder a 2 ∧ y ∈ openCylinder a 2 ∧
      deriv (gaussMap^[2]) x = 225 / 4 ∧
      |deriv (gaussMap^[2]) x| / |deriv (gaussMap^[2]) y| ≤ 4 ∧
      closedCylinder a 4 ⊆ openCylinder a 2 ∧
      ((1 / 2 : ℝ) ∈ closedCylinder (fun _ ↦ 1) 2 ∧
        (1 / 2 : ℝ) ∉ openCylinder (fun _ ↦ 1) 1) ∧
      ∀ [DecidablePred fun k ↦
        (cylinder (fun _ ↦ k) 1 ∩ Metric.ball (1 / 2 : ℝ) (1 / 30)).Nonempty],
        ((Finset.Icc 1 5).filter fun k ↦
          (cylinder (fun _ ↦ k) 1 ∩ Metric.ball (1 / 2 : ℝ) (1 / 30)).Nonempty).card ≤ 4 := by
  classical
  dsimp only
  have ha : ∀ j, 1 ≤ j → j ≤ 4 → 1 ≤ (fun i : ℕ ↦ i + 1) j := fun j _ _ ↦ Nat.succ_pos j
  have ha2 : ∀ j, 1 ≤ j → j ≤ 2 → 1 ≤ (fun i : ℕ ↦ i + 1) j := fun j _ _ ↦ Nat.succ_pos j
  obtain ⟨hq2, hqp2, hp2, hpp2⟩ := witness_seq_den_two
  have hopen2 : openCylinder (fun i : ℕ ↦ i + 1) 2 = Ioo (3 / 7 : ℝ) (4 / 9) := by
    rw [openCylinder_def, cylinderLeft_of_even _ even_two, cylinderRight_of_even _ even_two,
      hq2, hqp2, hp2, hpp2]
    norm_num
  have hxmem : (13 / 30 : ℝ) ∈ openCylinder (fun i : ℕ ↦ i + 1) 2 := by
    rw [hopen2]; norm_num
  have hymem : (16 / 37 : ℝ) ∈ openCylinder (fun i : ℕ ↦ i + 1) 2 := by
    rw [hopen2]; norm_num
  have hT2x : gaussMap^[2] (13 / 30 : ℝ) = 1 / 4 := by
    have h1 : gaussMap (13 / 30 : ℝ) = 4 / 13 := by
      rw [gaussMap_eq_fract_inv, Int.fract,
        show ⌊(13 / 30 : ℝ)⁻¹⌋ = 2 by rw [Int.floor_eq_iff]; norm_num]
      norm_num
    have h2 : gaussMap (4 / 13 : ℝ) = 1 / 4 := by
      rw [gaussMap_eq_fract_inv, Int.fract,
        show ⌊(4 / 13 : ℝ)⁻¹⌋ = 3 by rw [Int.floor_eq_iff]; norm_num]
      norm_num
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, h2]
  have hderivx : deriv (gaussMap^[2]) (13 / 30 : ℝ) = 225 / 4 := by
    rw [deriv_iterate_gaussMap_of_mem_openCylinder ha2 hxmem, hT2x, hq2, hqp2]
    norm_num
  have hsharp : (1 / 2 : ℝ) ∈ closedCylinder (fun _ ↦ 1) 2 ∧
      (1 / 2 : ℝ) ∉ openCylinder (fun _ ↦ 1) 1 := by
    have h12 : (1 / 2 : ℝ) ∈ cylinder (fun _ ↦ 1) 2 :=
      erratum_cylinder_endpoint_counterexample.2.2.1
    refine ⟨cylinder_subset_closedCylinder _ 2 h12, fun h ↦ ?_⟩
    exact erratum_cylinder_endpoint_counterexample.2.2.2.2.2.2.2
      (openCylinder_subset_cylinder _ 1 h)
  have hdisj : ((Finset.Icc 1 5 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ cylinder (fun _ ↦ k) 1) := fun i hi j hj hij ↦
    disjoint_cylinder_of_exists_ne (fun _ _ _ ↦ (Finset.mem_Icc.mp hi).1)
      (fun _ _ _ ↦ (Finset.mem_Icc.mp hj).1) ⟨1, le_rfl, le_rfl, hij⟩
  have hdiam : ∀ k ∈ Finset.Icc 1 5, (1 / 30 : ℝ) ≤ Metric.diam (cylinder (fun _ ↦ k) 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk5 : k ≤ 5 := (Finset.mem_Icc.mp hk).2
    rw [diam_cylinder (fun _ _ _ ↦ hk1)]
    simp only [cfDenSeq_one, cfDenPrev_one, Nat.cast_one]
    have hkr : (k : ℝ) ≤ 5 := by exact_mod_cast hk5
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  refine ⟨hxmem, hymem, hderivx, abs_deriv_iterate_gaussMap_div_le_four ha2 hxmem hymem,
    closedCylinder_subset_openCylinder_of_add_two_le (by omega) ha, hsharp, ?_⟩
  intro _
  exact card_filter_cylinder_inter_ball_le_four (Finset.Icc 1 5) (fun k _ ↦ k) (fun _ ↦ 1)
    (by norm_num : (0 : ℝ) < 1 / 30) le_rfl (1 / 2 : ℝ) hdisj hdiam

end Witnesses

end PaperLib.GenContFract
