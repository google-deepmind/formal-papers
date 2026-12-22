module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauCollocationExt

/-!
# Radau Runge–Kutta Methods, Stability at Infinity, and Symplectic-Dual Adjoint Tableaus
Develops the stability limit at infinity $R_T(\infty)$, the inverse-weight vector
$b^- = b^\top A^{-1}$, the symplectic-dual (adjoint) Butcher tableau
$\bar{T} = (\bar{A}, b, \bar{c})$, Butcher's simplifying assumption $D(r)$, duality between $C(q)$
and $D(r)$ under the adjoint tableau, and explicit verified 3-stage 5th-order Radau IIA (factored
onto `ButcherTableau.radauCollocation 2` from `RadauCollocationExt`) and Radau IA Butcher tableaus
together with the companion 3-point Radau IIA unit quadrature rule
(`Quadrature.radauRightUnitRule 2`).

## Main declarations
- Stability at infinity and inverse weights:
  `ButcherTableau.stabilityAtInfinity`, `ButcherTableau.stabilityAtInfinity_def`,
  `ButcherTableau.stabilityAtInfinity_eq_of_mulVec_eq_one`, `ButcherTableau.invWeights`,
  `ButcherTableau.invWeights_def`, `ButcherTableau.invWeights_apply`,
  `ButcherTableau.sum_invWeights_eq_one_sub_stabilityAtInfinity`,
  `ButcherTableau.invWeights_eq_single`, `ButcherTableau.stabilityAtInfinity_eq_zero`.
- Adjoint (symplectic-dual) Butcher tableau and Butcher simplifying assumption $D(r)$:
  `ButcherTableau.adjointTableau`, `ButcherTableau.adjointTableau_def`,
  `ButcherTableau.adjointTableau_matrix_apply`, `ButcherTableau.adjointTableau_weights_apply`,
  `ButcherTableau.adjointTableau_nodes_apply`, `ButcherTableau.adjointTableau_adjointTableau`,
  `ButcherTableau.det_adjointTableau_matrix`, `ButcherTableau.isUnit_det_adjointTableau_matrix_iff`,
  `ButcherTableau.adjointTableau_matrix_inv`, `ButcherTableau.adjointTableau_stabilityAtInfinity`,
  `ButcherTableau.HasAdjointOrder`, `ButcherTableau.hasAdjointOrder_def`,
  `ButcherTableau.hasAdjointOrder_iff`, `ButcherTableau.HasAdjointOrder.mono`,
  `ButcherTableau.adjointTableau_hasQuadratureOrder`,
  `ButcherTableau.HasAdjointOrder.adjointTableau_hasStageOrder`,
  `ButcherTableau.HasStageOrder.adjointTableau_hasAdjointOrder`.
- 3-stage Radau IIA and Radau IA Butcher tableaus and companion unit quadrature rule:
  `ButcherTableau.radauIIA3Tableau`, `ButcherTableau.radauIA3Tableau`,
  `ButcherTableau.radauIIA3UnitRule`, along with weight positivity, determinant (`1 / 60`), stiff
  accuracy, `R(∞) = 0`, inverse weights `![0, 0, 1]`, sharp $B(5)$, $C(3)/D(2)$ (Radau IIA) and
  $C(2)/D(3)$ (Radau IA) simplifying-assumption certificates, classical order 3, and degree-4
  quadrature exactness.

## References

* Radoslaw Pytlak, Damian Suski, *Numerical procedure for optimal control of hybrid systems with
  sliding modes, Part II*, arXiv:2101.07861 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace ButcherTableau

/-! ### Stability Limit at Infinity and Inverse-Weight Vector -/

section StabilityAtInfinity
variable {s : ℕ}

/-- The linear stability limit at infinity $R_T(\infty) = 1 - b^\top A^{-1} \mathbf{1}$ of an
`s`-stage Butcher tableau `T` (with Mathlib's totalized matrix inverse `T.matrix⁻¹`). -/
@[expose] noncomputable def stabilityAtInfinity (T : ButcherTableau s) : ℝ :=
  1 - dotProduct T.weights (T.matrix⁻¹ *ᵥ 1)

lemma stabilityAtInfinity_def (T : ButcherTableau s) :
    T.stabilityAtInfinity = 1 - dotProduct T.weights (T.matrix⁻¹ *ᵥ 1) := rfl

/-- When `IsUnit T.matrix.det` and `w` solves the nonsingular linear system `T.matrix *ᵥ w = 1`,
`T.stabilityAtInfinity` equals `1 - dotProduct T.weights w`. -/
theorem stabilityAtInfinity_eq_of_mulVec_eq_one (T : ButcherTableau s) (hA : IsUnit T.matrix.det)
    {w : Fin s → ℝ} (hw : T.matrix *ᵥ w = 1) :
    T.stabilityAtInfinity = 1 - dotProduct T.weights w := by
  have hw_eq : T.matrix⁻¹ *ᵥ 1 = w := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
  rw [stabilityAtInfinity_def, hw_eq]

/-- The inverse-weight vector $b^- = b^\top A^{-1}$ of an `s`-stage Butcher tableau `T`, with
components $b^-_i = \sum_j b_j (A^{-1})_{ji}$. -/
@[expose] noncomputable def invWeights (T : ButcherTableau s) : Fin s → ℝ :=
  T.weights ᵥ* T.matrix⁻¹

lemma invWeights_def (T : ButcherTableau s) : T.invWeights = T.weights ᵥ* T.matrix⁻¹ := rfl

@[simp, grind =] lemma invWeights_apply (T : ButcherTableau s) (i : Fin s) :
    T.invWeights i = ∑ j : Fin s, T.weights j * T.matrix⁻¹ j i := rfl

/-- The sum of the inverse-weight components equals $1 - R_T(\infty)$ for every tableau `T`. -/
theorem sum_invWeights_eq_one_sub_stabilityAtInfinity (T : ButcherTableau s) :
    (∑ i : Fin s, T.invWeights i) = 1 - T.stabilityAtInfinity := by
  rw [stabilityAtInfinity_def, sub_sub_cancel, Matrix.dotProduct_mulVec, ← invWeights_def]
  simp [dotProduct]

/-- For an invertible tableau whose `k`-th row equals the weight vector (`T.matrix k = T.weights`),
the inverse-weight vector $b^- = b^\top A^{-1}$ is the `k`-th standard basis vector
`Pi.single k 1`. -/
theorem invWeights_eq_single (T : ButcherTableau s) {k : Fin s} (hA : IsUnit T.matrix.det)
    (hk : T.matrix k = T.weights) : T.invWeights = Pi.single k 1 := by
  have hsingle : (Pi.single k (1 : ℝ)) ᵥ* T.matrix = T.weights := by
    ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply, hk]
  calc
    T.invWeights = ((Pi.single k (1 : ℝ)) ᵥ* T.matrix) ᵥ* T.matrix⁻¹ := by
      rw [invWeights_def, hsingle]
    _ = (Pi.single k (1 : ℝ)) ᵥ* (T.matrix * T.matrix⁻¹) := Matrix.vecMul_vecMul _ _ _
    _ = Pi.single k 1 := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.vecMul_one]

/-- For an invertible stiffly accurate tableau (there exists a stage row `k` with
`T.matrix k = T.weights`), the stability limit at infinity vanishes: $R_T(\infty) = 0$. -/
theorem stabilityAtInfinity_eq_zero (T : ButcherTableau s) (hA : IsUnit T.matrix.det)
    (hSA : ∃ k : Fin s, T.matrix k = T.weights) : T.stabilityAtInfinity = 0 := by
  obtain ⟨k, hk⟩ := hSA
  have hsum := T.sum_invWeights_eq_one_sub_stabilityAtInfinity
  rw [T.invWeights_eq_single hA hk, Finset.sum_pi_single'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum; linarith

end StabilityAtInfinity

/-! ### Adjoint (Symplectic-Dual) Butcher Tableau and Simplifying Assumption $D(r)$ -/

section AdjointTableau
variable {s : ℕ}

/-- The adjoint (symplectic-dual) Butcher tableau $\bar{T} = (\bar{A}, b, \bar{c})$ associated with
`T`, defined by $\bar{a}_{ij} = a_{ji} b_j / b_i$, $\bar{b}_i = b_i$, and
$\bar{c}_i = 1 - c_i$. -/
@[expose] noncomputable def adjointTableau (T : ButcherTableau s) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ T.matrix j i * T.weights j / T.weights i
  weights := T.weights
  nodes i := 1 - T.nodes i

lemma adjointTableau_def (T : ButcherTableau s) :
    T.adjointTableau =
      ⟨Matrix.of fun i j ↦ T.matrix j i * T.weights j / T.weights i,
        T.weights, fun i ↦ 1 - T.nodes i⟩ := rfl

@[simp, grind =] lemma adjointTableau_matrix_apply (T : ButcherTableau s) (i j : Fin s) :
    T.adjointTableau.matrix i j = T.matrix j i * T.weights j / T.weights i := rfl

@[simp, grind =] lemma adjointTableau_weights_apply (T : ButcherTableau s) (i : Fin s) :
    T.adjointTableau.weights i = T.weights i := rfl

@[simp, grind =] lemma adjointTableau_nodes_apply (T : ButcherTableau s) (i : Fin s) :
    T.adjointTableau.nodes i = 1 - T.nodes i := rfl

/-- When every quadrature weight of `T` is nonzero, `adjointTableau` is an involution. -/
theorem adjointTableau_adjointTableau (T : ButcherTableau s) (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.adjointTableau = T := by
  ext i j
  · simp only [adjointTableau_matrix_apply, adjointTableau_weights_apply]
    have hbi := hb i; have hbj := hb j; field_simp
  · rfl
  · simp [adjointTableau_nodes_apply]

private lemma adjointTableau_matrix_eq_conj (T : ButcherTableau s) :
    T.adjointTableau.matrix =
      Matrix.diagonal (fun i ↦ (T.weights i)⁻¹) * T.matrixᵀ * Matrix.diagonal T.weights := by
  ext i j
  simp only [adjointTableau_matrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.transpose_apply]
  ring

private lemma diagonal_weights_mul_inv {T : ButcherTableau s} (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    Matrix.diagonal T.weights * Matrix.diagonal (fun i ↦ (T.weights i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hb i)]
  · simp [hij]

private lemma diagonal_inv_mul_weights {T : ButcherTableau s} (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    Matrix.diagonal (fun i ↦ (T.weights i)⁻¹) * Matrix.diagonal T.weights = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (hb i)]
  · simp [hij]

/-- The adjoint tableau matrix has the same determinant as `T.matrix` whenever every weight
`T.weights i` is nonzero. -/
theorem det_adjointTableau_matrix (T : ButcherTableau s) (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.matrix.det = T.matrix.det := by
  rw [T.adjointTableau_matrix_eq_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, Matrix.det_transpose]
  have hprod : (∏ i : Fin s, (T.weights i)⁻¹) * (∏ i : Fin s, T.weights i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hb i)
  calc
    (∏ i : Fin s, (T.weights i)⁻¹) * T.matrix.det * ∏ i : Fin s, T.weights i
        = ((∏ i : Fin s, (T.weights i)⁻¹) * ∏ i : Fin s, T.weights i) * T.matrix.det := by ring
    _ = T.matrix.det := by rw [hprod, one_mul]

/-- Invertibility of `T.adjointTableau.matrix` is equivalent to invertibility of `T.matrix` whenever
all quadrature weights are nonzero. -/
theorem isUnit_det_adjointTableau_matrix_iff (T : ButcherTableau s)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    IsUnit T.adjointTableau.matrix.det ↔ IsUnit T.matrix.det := by
  rw [T.det_adjointTableau_matrix hb]

/-- Inverse of the adjoint tableau matrix:
$\bar{A}^{-1} = B^{-1} (A^{-1})^\top B$ whenever `IsUnit T.matrix.det` and all weights are
nonzero. -/
theorem adjointTableau_matrix_inv (T : ButcherTableau s) (hA : IsUnit T.matrix.det)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.matrix⁻¹ =
      Matrix.diagonal (fun i ↦ (T.weights i)⁻¹) * (T.matrix⁻¹)ᵀ * Matrix.diagonal T.weights := by
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal T.weights
  let Binv : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal (fun i ↦ (T.weights i)⁻¹)
  have hAinvT : T.matrixᵀ * (T.matrix⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hA, Matrix.transpose_one]
  refine Matrix.inv_eq_right_inv ?_
  rw [T.adjointTableau_matrix_eq_conj]
  change (Binv * T.matrixᵀ * B) * (Binv * (T.matrix⁻¹)ᵀ * B) = 1
  calc
    (Binv * T.matrixᵀ * B) * (Binv * (T.matrix⁻¹)ᵀ * B)
        = Binv * T.matrixᵀ * (B * Binv) * (T.matrix⁻¹)ᵀ * B := by simp only [Matrix.mul_assoc]
    _ = Binv * (T.matrixᵀ * (T.matrix⁻¹)ᵀ) * B := by
          rw [diagonal_weights_mul_inv hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Binv * B := by rw [hAinvT, Matrix.mul_one]
    _ = 1 := diagonal_inv_mul_weights hb

/-- The stability limit at infinity is invariant under taking the adjoint tableau:
$R_{\bar{T}}(\infty) = R_T(\infty)$ whenever `IsUnit T.matrix.det` and all weights are nonzero. -/
theorem adjointTableau_stabilityAtInfinity (T : ButcherTableau s) (hA : IsUnit T.matrix.det)
    (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.stabilityAtInfinity = T.stabilityAtInfinity := by
  rw [stabilityAtInfinity_def, stabilityAtInfinity_def, T.adjointTableau_matrix_inv hA hb]
  congr 1
  have hvec :
      T.adjointTableau.weights ᵥ*
          (Matrix.diagonal (fun i ↦ (T.weights i)⁻¹) * (T.matrix⁻¹)ᵀ *
            Matrix.diagonal T.weights) =
        fun j ↦ (∑ i : Fin s, T.matrix⁻¹ j i) * T.weights j := by
    ext j
    simp only [Matrix.vecMul, dotProduct, adjointTableau_weights_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi := hb i; field_simp
  rw [Matrix.dotProduct_mulVec, hvec]
  simp only [dotProduct, Matrix.mulVec, Pi.one_apply, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Butcher simplifying assumption $D(r)$ (adjoint order $r$):
$\sum_i b_i c_i^{k - 1} a_{ij} = \frac{b_j}{k}(1 - c_j^k)$ for every stage $j$ and
$1 \le k \le r$. -/
@[expose] def HasAdjointOrder (T : ButcherTableau s) (r : ℕ) : Prop :=
  ∀ j : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ r →
    (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1) * T.matrix i j) =
      T.weights j / k * (1 - T.nodes j ^ k)

lemma hasAdjointOrder_def (T : ButcherTableau s) (r : ℕ) :
    T.HasAdjointOrder r =
      ∀ j : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ r →
        (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1) * T.matrix i j) =
          T.weights j / k * (1 - T.nodes j ^ k) := rfl

@[grind =] lemma hasAdjointOrder_iff {T : ButcherTableau s} {r : ℕ} :
    T.HasAdjointOrder r ↔
      ∀ j : Fin s, ∀ k : ℕ, 1 ≤ k → k ≤ r →
        (∑ i : Fin s, T.weights i * T.nodes i ^ (k - 1) * T.matrix i j) =
          T.weights j / k * (1 - T.nodes j ^ k) := Iff.rfl

/-- Adjoint order $D(r)$ is downward-monotone in `r`. -/
theorem HasAdjointOrder.mono {T : ButcherTableau s} {r₁ r₂ : ℕ} (h : T.HasAdjointOrder r₂)
    (hr : r₁ ≤ r₂) : T.HasAdjointOrder r₁ :=
  fun j k hk1 hkr ↦ h j k hk1 (hkr.trans hr)

private lemma choose_mul_inv_add_one (n m : ℕ) :
    (n.choose m : ℝ) * ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ * ((n + 1).choose (m + 1) : ℝ) := by
  have hbin : ((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
      ((n : ℝ) + 1) * (n.choose m : ℝ) := by exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; linarith

private lemma one_sub_pow_eq_sum (n : ℕ) (x : ℝ) :
    (1 - x) ^ n = ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * x ^ m := by
  have hbin := add_pow (-x) (1 : ℝ) n
  simp only [one_pow, mul_one] at hbin
  rw [show -x + 1 = 1 - x by ring] at hbin; rw [hbin]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (-x) ^ m = (-1 : ℝ) ^ m * x ^ m by rw [← mul_pow, neg_one_mul]]
  ring

private lemma sum_choose_neg_pow_succ (n : ℕ) (c : ℝ) :
    (∑ m ∈ Finset.range (n + 1), ((n + 1).choose (m + 1) : ℝ) * (-c) ^ (m + 1)) =
      (1 - c) ^ (n + 1) - 1 := by
  have h : (∑ m ∈ Finset.range (n + 2), ((n + 1).choose m : ℝ) * (-c) ^ m) =
      (1 - c) ^ (n + 1) := by
    have hpow := add_pow (-c) (1 : ℝ) (n + 1)
    simp only [one_pow, mul_one] at hpow
    rw [show -c + 1 = 1 - c by ring] at hpow
    simpa [mul_comm] using hpow.symm
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at h
  linarith

private lemma sum_choose_neg_one_pow_inv (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((m : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((m : ℝ) + 1)⁻¹ =
        ((n : ℝ) + 1)⁻¹ * (-(((n + 1).choose (m + 1) : ℝ) * (-1 : ℝ) ^ (m + 1))) := fun m _ ↦ by
    calc
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((m : ℝ) + 1)⁻¹
          = (((n : ℝ) + 1)⁻¹ * ((n + 1).choose (m + 1) : ℝ)) * (-1 : ℝ) ^ m := by
              rw [← choose_mul_inv_add_one]; ring
      _ = ((n : ℝ) + 1)⁻¹ * (-(((n + 1).choose (m + 1) : ℝ) * (-1 : ℝ) ^ (m + 1))) := by
              rw [pow_succ (-1 : ℝ) m]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_neg_distrib,
    sum_choose_neg_pow_succ n 1]
  norm_num

private lemma sum_choose_neg_one_pow_one_sub_pow (n : ℕ) (c : ℝ) :
    (∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((1 - c ^ (m + 1)) / ((m : ℝ) + 1))) =
      (1 - c) ^ (n + 1) / ((n : ℝ) + 1) := by
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((1 - c ^ (m + 1)) / ((m : ℝ) + 1)) =
        ((n : ℝ) + 1)⁻¹ * (-(((n + 1).choose (m + 1) : ℝ) * (-1 : ℝ) ^ (m + 1)) +
          ((n + 1).choose (m + 1) : ℝ) * (-c) ^ (m + 1)) := fun m _ ↦ by
    have hnegc : (-c) ^ (m + 1) = (-1 : ℝ) ^ m * (-1) * c ^ (m + 1) := by
      rw [← neg_one_mul c, mul_pow (-1 : ℝ) c (m + 1), pow_succ (-1 : ℝ) m]
    calc
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((1 - c ^ (m + 1)) / ((m : ℝ) + 1))
          = (((n : ℝ) + 1)⁻¹ * ((n + 1).choose (m + 1) : ℝ)) *
              ((-1 : ℝ) ^ m * (1 - c ^ (m + 1))) := by rw [← choose_mul_inv_add_one]; ring
      _ = ((n : ℝ) + 1)⁻¹ * (-(((n + 1).choose (m + 1) : ℝ) * (-1 : ℝ) ^ (m + 1)) +
            ((n + 1).choose (m + 1) : ℝ) * (-c) ^ (m + 1)) := by
          rw [hnegc, pow_succ (-1 : ℝ) m]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_choose_neg_pow_succ n 1, sum_choose_neg_pow_succ n c]
  norm_num; ring

/-- Quadrature order $B(p)$ is preserved under taking the adjoint tableau. -/
theorem adjointTableau_hasQuadratureOrder {T : ButcherTableau s} {p : ℕ}
    (hB : T.HasQuadratureOrder p) : T.adjointTableau.HasQuadratureOrder p := by
  rw [hasQuadratureOrder_iff] at hB ⊢
  intro k hk1 hkp
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  simp only [adjointTableau_weights_apply, adjointTableau_nodes_apply, add_tsub_cancel_right]
  have hexp : ∀ i : Fin s,
      T.weights i * (1 - T.nodes i) ^ n =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.weights i * T.nodes i ^ m) := fun i ↦ by
    rw [one_sub_pow_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      (∑ i : Fin s, ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.weights i * T.nodes i ^ m)) =
        ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((m : ℝ) + 1)⁻¹ := fun m hm ↦ by
    rw [← Finset.mul_sum]
    have hBm := hB (m + 1) (Nat.succ_pos m) (by have := Finset.mem_range.mp hm; omega)
    simpa [add_tsub_cancel_right] using congrArg (((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ·) hBm
  rw [Finset.sum_congr rfl hterm, sum_choose_neg_one_pow_inv]; push_cast; rfl

/-- **Adjoint duality ($D(r) \implies C(r)$)**: if `T` has nonzero weights and satisfies Butcher's
simplifying assumption $D(r)$, then its adjoint tableau `T.adjointTableau` satisfies $C(r)$. -/
theorem HasAdjointOrder.adjointTableau_hasStageOrder {T : ButcherTableau s} {r : ℕ}
    (hD : T.HasAdjointOrder r) (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.HasStageOrder r := by
  rw [hasAdjointOrder_iff] at hD; rw [hasStageOrder_iff]
  intro i k hk1 hkr
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  simp only [adjointTableau_matrix_apply, adjointTableau_nodes_apply, add_tsub_cancel_right]
  have hmul : (∑ j : Fin s, T.matrix j i * T.weights j / T.weights i * (1 - T.nodes j) ^ n) =
      (T.weights i)⁻¹ *
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * (-1 : ℝ) ^ m) *
            (∑ j : Fin s, T.weights j * T.nodes j ^ m * T.matrix j i) := by
    rw [Finset.mul_sum]
    have hexp : ∀ j : Fin s,
        T.matrix j i * T.weights j / T.weights i * (1 - T.nodes j) ^ n =
          ∑ m ∈ Finset.range (n + 1), (T.weights i)⁻¹ *
            (((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.weights j * T.nodes j ^ m * T.matrix j i)) :=
      fun j ↦ by
        rw [one_sub_pow_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hmul]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) *
          (∑ j : Fin s, T.weights j * T.nodes j ^ m * T.matrix j i) =
        T.weights i * (((n.choose m : ℝ) * (-1 : ℝ) ^ m) *
          ((1 - T.nodes i ^ (m + 1)) / ((m : ℝ) + 1))) := fun m hm ↦ by
    have hDm := hD i (m + 1) (Nat.succ_pos m) (by have := Finset.mem_range.mp hm; omega)
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at hDm
    rw [hDm]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_neg_one_pow_one_sub_pow,
    ← mul_assoc, inv_mul_cancel₀ (hb i), one_mul]
  push_cast; rfl

/-- **Adjoint duality ($C(q) \implies D(q)$)**: if `T` has nonzero weights and satisfies Butcher's
simplifying assumption $C(q)$, then its adjoint tableau `T.adjointTableau` satisfies $D(q)$. -/
theorem HasStageOrder.adjointTableau_hasAdjointOrder {T : ButcherTableau s} {q : ℕ}
    (hC : T.HasStageOrder q) (hb : ∀ i : Fin s, T.weights i ≠ 0) :
    T.adjointTableau.HasAdjointOrder q := by
  rw [hasStageOrder_iff] at hC; rw [hasAdjointOrder_iff]
  intro j k hk1 hkq
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  simp only [adjointTableau_weights_apply, adjointTableau_nodes_apply,
    adjointTableau_matrix_apply, add_tsub_cancel_right]
  have hsum_eq :
      (∑ i : Fin s, T.weights i * (1 - T.nodes i) ^ n *
          (T.matrix j i * T.weights j / T.weights i)) =
        T.weights j * ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (∑ i : Fin s, T.matrix j i * T.nodes i ^ m) := by
    rw [Finset.mul_sum]
    have hexp : ∀ i : Fin s,
        T.weights i * (1 - T.nodes i) ^ n * (T.matrix j i * T.weights j / T.weights i) =
          ∑ m ∈ Finset.range (n + 1),
            T.weights j * (((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.matrix j i * T.nodes i ^ m)) :=
      fun i ↦ by
        have hbi := hb i
        have hc : T.weights i * (1 - T.nodes i) ^ n * (T.matrix j i * T.weights j / T.weights i) =
            T.weights j * (T.matrix j i * (1 - T.nodes i) ^ n) := by field_simp
        rw [hc, one_sub_pow_eq_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_eq]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (∑ i : Fin s, T.matrix j i * T.nodes i ^ m) =
        ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.nodes j ^ (m + 1) / ((m : ℝ) + 1)) := fun m hm ↦ by
    have hCm := hC j (m + 1) (Nat.succ_pos m) (by have := Finset.mem_range.mp hm; omega)
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at hCm; rw [hCm]
  rw [Finset.sum_congr rfl hterm]
  have hcomb :
      (∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.nodes j ^ (m + 1) / ((m : ℝ) + 1))) =
        (1 - (1 - T.nodes j) ^ (n + 1)) / ((n : ℝ) + 1) := by
    have hdiff := sum_choose_neg_one_pow_one_sub_pow n (T.nodes j)
    have h1 := sum_choose_neg_one_pow_inv n
    have hsplit :
        (∑ m ∈ Finset.range (n + 1),
            ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((1 - T.nodes j ^ (m + 1)) / ((m : ℝ) + 1))) =
          (∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * ((m : ℝ) + 1)⁻¹) -
            (∑ m ∈ Finset.range (n + 1),
              ((n.choose m : ℝ) * (-1 : ℝ) ^ m) * (T.nodes j ^ (m + 1) / ((m : ℝ) + 1))) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, h1] at hdiff
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp at hdiff ⊢; linarith
  rw [hcomb]; push_cast; ring

end AdjointTableau

/-! ### Three-Stage 5th-Order Radau IIA and Radau IA Butcher Tableaus -/

section RadauThreeStage

private lemma sq_sqrt_six : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

private lemma cube_sqrt_six : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by
  rw [show Real.sqrt 6 ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 by ring, sq_sqrt_six]

private lemma pow_four_sqrt_six : Real.sqrt 6 ^ 4 = 36 := by
  rw [show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, sq_sqrt_six]; norm_num

private lemma sqrt_six_lt_three : Real.sqrt 6 < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_six_pos : 0 < Real.sqrt 6 := by positivity

/-- The 3-stage, 5th-order stiffly accurate Radau IIA Runge–Kutta Butcher tableau with nodes
$c = \bigl(\frac{4 - \sqrt{6}}{10}, \frac{4 + \sqrt{6}}{10}, 1\bigr)$ and weights
$b = \bigl(\frac{16 - \sqrt{6}}{36}, \frac{16 + \sqrt{6}}{36}, \frac{1}{9}\bigr)$. -/
@[expose] noncomputable def radauIIA3Tableau : ButcherTableau 3 := radauCollocation 2

lemma radauIIA3Tableau_def :
    radauIIA3Tableau =
      ⟨Matrix.of
          ![![(88 - 7 * Real.sqrt 6) / 360, (296 - 169 * Real.sqrt 6) / 1800,
              (-2 + 3 * Real.sqrt 6) / 225],
            ![(296 + 169 * Real.sqrt 6) / 1800, (88 + 7 * Real.sqrt 6) / 360,
              (-2 - 3 * Real.sqrt 6) / 225],
            ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9]],
        ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9],
        ![(4 - Real.sqrt 6) / 10, (4 + Real.sqrt 6) / 10, 1]⟩ :=
  radauCollocation_two_eq

@[simp, grind =] lemma radauIIA3Tableau_matrix_zero_zero :
    radauIIA3Tableau.matrix 0 0 = (88 - 7 * Real.sqrt 6) / 360 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_zero_one :
    radauIIA3Tableau.matrix 0 1 = (296 - 169 * Real.sqrt 6) / 1800 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_zero_two :
    radauIIA3Tableau.matrix 0 2 = (-2 + 3 * Real.sqrt 6) / 225 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_one_zero :
    radauIIA3Tableau.matrix 1 0 = (296 + 169 * Real.sqrt 6) / 1800 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_one_one :
    radauIIA3Tableau.matrix 1 1 = (88 + 7 * Real.sqrt 6) / 360 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_one_two :
    radauIIA3Tableau.matrix 1 2 = (-2 - 3 * Real.sqrt 6) / 225 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_two_zero :
    radauIIA3Tableau.matrix 2 0 = (16 - Real.sqrt 6) / 36 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_two_one :
    radauIIA3Tableau.matrix 2 1 = (16 + Real.sqrt 6) / 36 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_matrix_two_two : radauIIA3Tableau.matrix 2 2 = 1 / 9 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_weights_zero :
    radauIIA3Tableau.weights 0 = (16 - Real.sqrt 6) / 36 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_weights_one :
    radauIIA3Tableau.weights 1 = (16 + Real.sqrt 6) / 36 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_weights_two : radauIIA3Tableau.weights 2 = 1 / 9 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_nodes_zero :
    radauIIA3Tableau.nodes 0 = (4 - Real.sqrt 6) / 10 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_nodes_one :
    radauIIA3Tableau.nodes 1 = (4 + Real.sqrt 6) / 10 := by
  rw [radauIIA3Tableau_def]; rfl

@[simp, grind =] lemma radauIIA3Tableau_nodes_two : radauIIA3Tableau.nodes 2 = 1 := by
  rw [radauIIA3Tableau_def]; rfl

/-- Every quadrature weight of `radauIIA3Tableau` is strictly positive. -/
theorem radauIIA3Tableau_weights_pos (i : Fin 3) : 0 < radauIIA3Tableau.weights i :=
  radauCollocation_weights_pos 2 i

private lemma radauIIA3Tableau_weights_ne_zero (i : Fin 3) : radauIIA3Tableau.weights i ≠ 0 :=
  (radauIIA3Tableau_weights_pos i).ne'

/-- The quadrature weights of `radauIIA3Tableau` sum to `1`. -/
theorem radauIIA3Tableau_sum_weights : (∑ i : Fin 3, radauIIA3Tableau.weights i) = 1 := by
  simp only [Fin.sum_univ_three, radauIIA3Tableau_weights_zero, radauIIA3Tableau_weights_one,
    radauIIA3Tableau_weights_two]; ring

/-- Every stage node of `radauIIA3Tableau` lies in the unit interval `[0, 1]`. -/
theorem radauIIA3Tableau_nodes_mem_Icc (i : Fin 3) :
    radauIIA3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 :=
  Quadrature.radauRightUnitNodes_mem_Icc 2 i

/-- The determinant of the 3-stage Radau IIA matrix equals `1 / 60`. -/
theorem radauIIA3Tableau_det : radauIIA3Tableau.matrix.det = 1 / 60 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, radauIIA3Tableau_matrix_zero_zero, radauIIA3Tableau_matrix_zero_one,
    radauIIA3Tableau_matrix_zero_two, radauIIA3Tableau_matrix_one_zero,
    radauIIA3Tableau_matrix_one_one, radauIIA3Tableau_matrix_one_two,
    radauIIA3Tableau_matrix_two_zero, radauIIA3Tableau_matrix_two_one,
    radauIIA3Tableau_matrix_two_two]
  ring_nf; rw [sq_sqrt_six]; ring

/-- The 3-stage Radau IIA matrix is nonsingular (`IsUnit radauIIA3Tableau.matrix.det`). -/
theorem radauIIA3Tableau_isUnit_det : IsUnit radauIIA3Tableau.matrix.det := by
  rw [radauIIA3Tableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The 3-stage Radau IIA tableau is stiffly accurate: its last row equals its weight vector. -/
theorem radauIIA3Tableau_stifflyAccurate :
    radauIIA3Tableau.matrix 2 = radauIIA3Tableau.weights :=
  radauCollocation_last_row_eq_weights 2

/-- The inverse-weight vector of `radauIIA3Tableau` is `![0, 0, 1]`. -/
theorem radauIIA3Tableau_invWeights : radauIIA3Tableau.invWeights = ![0, 0, 1] := by
  rw [radauIIA3Tableau.invWeights_eq_single radauIIA3Tableau_isUnit_det
    radauIIA3Tableau_stifflyAccurate]; ext j; fin_cases j <;> simp

/-- The stability limit at infinity of `radauIIA3Tableau` is `0`. -/
theorem radauIIA3Tableau_stabilityAtInfinity : radauIIA3Tableau.stabilityAtInfinity = 0 :=
  radauIIA3Tableau.stabilityAtInfinity_eq_zero radauIIA3Tableau_isUnit_det
    ⟨2, radauIIA3Tableau_stifflyAccurate⟩

/-- `radauIIA3Tableau` satisfies Butcher's quadrature simplifying assumption $B(5)$. -/
theorem radauIIA3Tableau_hasQuadratureOrder_five : radauIIA3Tableau.HasQuadratureOrder 5 :=
  radauCollocation_hasQuadratureOrder 2

/-- Sharpness of $B(5)$: `radauIIA3Tableau` does not satisfy $B(6)$. -/
theorem not_radauIIA3Tableau_hasQuadratureOrder_six :
    ¬ radauIIA3Tableau.HasQuadratureOrder 6 :=
  not_radauCollocation_hasQuadratureOrder 2

/-- `radauIIA3Tableau` satisfies Butcher's stage-order simplifying assumption $C(3)$. -/
theorem radauIIA3Tableau_hasStageOrder_three : radauIIA3Tableau.HasStageOrder 3 :=
  radauCollocation_hasStageOrder 2

/-- Sharpness of $C(3)$: `radauIIA3Tableau` does not satisfy $C(4)$. -/
theorem not_radauIIA3Tableau_hasStageOrder_four : ¬ radauIIA3Tableau.HasStageOrder 4 := by
  intro h; have h04 := h 0 4 (by omega) le_rfl
  simp only [Fin.sum_univ_three, radauIIA3Tableau_matrix_zero_zero,
    radauIIA3Tableau_matrix_zero_one, radauIIA3Tableau_matrix_zero_two,
    radauIIA3Tableau_nodes_zero, radauIIA3Tableau_nodes_one, radauIIA3Tableau_nodes_two] at h04
  norm_num at h04
  have hdiff :
      (88 - 7 * Real.sqrt 6) / 360 * ((4 - Real.sqrt 6) / 10) ^ 3 +
        (296 - 169 * Real.sqrt 6) / 1800 * ((4 + Real.sqrt 6) / 10) ^ 3 +
        (-2 + 3 * Real.sqrt 6) / 225 - ((4 - Real.sqrt 6) / 10) ^ 4 / 4 =
        9 / 10000 + 3 / 1250 * Real.sqrt 6 := by
    ring_nf; rw [pow_four_sqrt_six, cube_sqrt_six, sq_sqrt_six]; ring
  linarith [sqrt_six_pos]

/-- `radauIIA3Tableau` satisfies Butcher's adjoint simplifying assumption $D(2)$. -/
theorem radauIIA3Tableau_hasAdjointOrder_two : radauIIA3Tableau.HasAdjointOrder 2 := by
  rw [hasAdjointOrder_iff]; intro j k hk1 hk2
  fin_cases j <;> interval_cases k <;>
    simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      radauIIA3Tableau_matrix_zero_zero, radauIIA3Tableau_matrix_zero_one,
      radauIIA3Tableau_matrix_zero_two, radauIIA3Tableau_matrix_one_zero,
      radauIIA3Tableau_matrix_one_one, radauIIA3Tableau_matrix_one_two,
      radauIIA3Tableau_matrix_two_zero, radauIIA3Tableau_matrix_two_one,
      radauIIA3Tableau_matrix_two_two, radauIIA3Tableau_weights_zero,
      radauIIA3Tableau_weights_one, radauIIA3Tableau_weights_two,
      radauIIA3Tableau_nodes_zero, radauIIA3Tableau_nodes_one, radauIIA3Tableau_nodes_two] <;>
    norm_num <;> ring_nf
  · rw [sq_sqrt_six]; ring
  · rw [cube_sqrt_six, sq_sqrt_six]; ring
  · rw [sq_sqrt_six]; ring
  · rw [cube_sqrt_six, sq_sqrt_six]; ring
  · rw [sq_sqrt_six]; ring
  · rw [sq_sqrt_six]; ring

/-- Sharpness of $D(2)$: `radauIIA3Tableau` does not satisfy $D(3)$. -/
theorem not_radauIIA3Tableau_hasAdjointOrder_three : ¬ radauIIA3Tableau.HasAdjointOrder 3 := by
  intro h; have h23 := h 2 3 (by omega) le_rfl
  simp only [Fin.sum_univ_three, radauIIA3Tableau_matrix_zero_two,
    radauIIA3Tableau_matrix_one_two, radauIIA3Tableau_matrix_two_two,
    radauIIA3Tableau_weights_zero, radauIIA3Tableau_weights_one, radauIIA3Tableau_weights_two,
    radauIIA3Tableau_nodes_zero, radauIIA3Tableau_nodes_one, radauIIA3Tableau_nodes_two] at h23
  norm_num at h23
  have hdiff :
      (16 - Real.sqrt 6) / 36 * ((4 - Real.sqrt 6) / 10) ^ 2 * ((-2 + 3 * Real.sqrt 6) / 225) +
        (16 + Real.sqrt 6) / 36 * ((4 + Real.sqrt 6) / 10) ^ 2 * ((-2 - 3 * Real.sqrt 6) / 225) +
        1 / 81 = 1 / 270 := by ring_nf; rw [pow_four_sqrt_six, sq_sqrt_six]; ring
  linarith

/-- `radauIIA3Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem radauIIA3Tableau_isNodeConsistent : radauIIA3Tableau.IsNodeConsistent :=
  radauCollocation_isNodeConsistent 2

/-- `radauIIA3Tableau` satisfies the classical order-3 Butcher conditions. -/
theorem radauIIA3Tableau_isOrderThree : radauIIA3Tableau.IsOrderThree :=
  radauCollocation_isOrderThree (M := 2) (by omega)

/-- The 3-stage, 5th-order Radau IA Runge–Kutta Butcher tableau, defined as the symplectic-dual
adjoint tableau `radauIIA3Tableau.adjointTableau`. -/
@[expose] noncomputable def radauIA3Tableau : ButcherTableau 3 := radauIIA3Tableau.adjointTableau

lemma radauIA3Tableau_def : radauIA3Tableau = radauIIA3Tableau.adjointTableau := rfl

/-- Explicit closed-form nodes of `radauIA3Tableau`:
`c̄ = ![(6 + √6) / 10, (6 - √6) / 10, 0]`. -/
theorem radauIA3Tableau_nodes :
    radauIA3Tableau.nodes = ![(6 + Real.sqrt 6) / 10, (6 - Real.sqrt 6) / 10, 0] := by
  ext i; fin_cases i
  · change 1 - radauIIA3Tableau.nodes 0 = (6 + Real.sqrt 6) / 10
    rw [radauIIA3Tableau_nodes_zero]; ring
  · change 1 - radauIIA3Tableau.nodes 1 = (6 - Real.sqrt 6) / 10
    rw [radauIIA3Tableau_nodes_one]; ring
  · change 1 - radauIIA3Tableau.nodes 2 = 0
    rw [radauIIA3Tableau_nodes_two]; ring

/-- Explicit closed-form weights of `radauIA3Tableau`:
`b̄ = ![(16 - √6) / 36, (16 + √6) / 36, 1 / 9]`. -/
theorem radauIA3Tableau_weights :
    radauIA3Tableau.weights = ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] := by
  change radauIIA3Tableau.weights = _
  rw [radauIIA3Tableau_def]

/-- Explicit closed-form matrix entries of `radauIA3Tableau`. -/
theorem radauIA3Tableau_matrix :
    radauIA3Tableau.matrix = Matrix.of
      ![![(88 - 7 * Real.sqrt 6) / 360, (88 + 43 * Real.sqrt 6) / 360, 1 / 9],
        ![(88 - 43 * Real.sqrt 6) / 360, (88 + 7 * Real.sqrt 6) / 360, 1 / 9],
        ![(-1 + Real.sqrt 6) / 18, (-1 - Real.sqrt 6) / 18, 1 / 9]] := by
  have hb0 : (16 - Real.sqrt 6) / 36 ≠ 0 := by linarith [sqrt_six_lt_three]
  have hb1 : (16 + Real.sqrt 6) / 36 ≠ 0 := by linarith [sqrt_six_pos]
  have hb2 : (1 / 9 : ℝ) ≠ 0 := by norm_num
  ext i j; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, adjointTableau_matrix_apply, radauIA3Tableau_def,
      radauIIA3Tableau_matrix_zero_zero, radauIIA3Tableau_weights_zero]
    exact mul_div_cancel_right₀ _ hb0
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_one_zero, radauIIA3Tableau_weights_one,
      radauIIA3Tableau_weights_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_iff hb0]; ring_nf; rw [sq_sqrt_six]; ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_two_zero, radauIIA3Tableau_weights_two,
      radauIIA3Tableau_weights_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [div_eq_iff hb0]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_zero_one, radauIIA3Tableau_weights_zero,
      radauIIA3Tableau_weights_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_eq_iff hb1]; ring_nf; rw [sq_sqrt_six]; ring
  · simp only [Fin.mk_one, Fin.isValue, adjointTableau_matrix_apply, radauIA3Tableau_def,
      radauIIA3Tableau_matrix_one_one, radauIIA3Tableau_weights_one]
    exact mul_div_cancel_right₀ _ hb1
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_two_one, radauIIA3Tableau_weights_two,
      radauIIA3Tableau_weights_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_eq_iff hb1]; ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_zero_two, radauIIA3Tableau_weights_zero,
      radauIIA3Tableau_weights_two, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_zero]
    rw [div_eq_iff hb2]; ring_nf; rw [sq_sqrt_six]; ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, adjointTableau_matrix_apply,
      radauIA3Tableau_def, radauIIA3Tableau_matrix_one_two, radauIIA3Tableau_weights_one,
      radauIIA3Tableau_weights_two, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_eq_iff hb2]; ring_nf; rw [sq_sqrt_six]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, adjointTableau_matrix_apply, radauIA3Tableau_def,
      radauIIA3Tableau_matrix_two_two, radauIIA3Tableau_weights_two]
    exact mul_div_cancel_right₀ _ hb2

/-- Every quadrature weight of `radauIA3Tableau` is strictly positive. -/
theorem radauIA3Tableau_weights_pos (i : Fin 3) : 0 < radauIA3Tableau.weights i :=
  radauIIA3Tableau_weights_pos i

/-- The determinant of the 3-stage Radau IA matrix equals `1 / 60`. -/
theorem radauIA3Tableau_det : radauIA3Tableau.matrix.det = 1 / 60 := by
  rw [radauIA3Tableau_def, radauIIA3Tableau.det_adjointTableau_matrix
    radauIIA3Tableau_weights_ne_zero, radauIIA3Tableau_det]

/-- The 3-stage Radau IA matrix is nonsingular (`IsUnit radauIA3Tableau.matrix.det`). -/
theorem radauIA3Tableau_isUnit_det : IsUnit radauIA3Tableau.matrix.det := by
  rw [radauIA3Tableau_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- The stability limit at infinity of `radauIA3Tableau` is `0`. -/
theorem radauIA3Tableau_stabilityAtInfinity : radauIA3Tableau.stabilityAtInfinity = 0 := by
  rw [radauIA3Tableau_def, radauIIA3Tableau.adjointTableau_stabilityAtInfinity
    radauIIA3Tableau_isUnit_det radauIIA3Tableau_weights_ne_zero,
    radauIIA3Tableau_stabilityAtInfinity]

/-- `radauIA3Tableau` satisfies Butcher's quadrature simplifying assumption $B(5)$. -/
theorem radauIA3Tableau_hasQuadratureOrder_five : radauIA3Tableau.HasQuadratureOrder 5 :=
  adjointTableau_hasQuadratureOrder radauIIA3Tableau_hasQuadratureOrder_five

/-- Sharpness of $B(5)$: `radauIA3Tableau` does not satisfy $B(6)$. -/
theorem not_radauIA3Tableau_hasQuadratureOrder_six : ¬ radauIA3Tableau.HasQuadratureOrder 6 := by
  intro h; have hIIA := adjointTableau_hasQuadratureOrder h
  rw [radauIA3Tableau_def,
    radauIIA3Tableau.adjointTableau_adjointTableau radauIIA3Tableau_weights_ne_zero] at hIIA
  exact not_radauIIA3Tableau_hasQuadratureOrder_six hIIA

/-- `radauIA3Tableau` satisfies Butcher's stage-order simplifying assumption $C(2)$. -/
theorem radauIA3Tableau_hasStageOrder_two : radauIA3Tableau.HasStageOrder 2 :=
  radauIIA3Tableau_hasAdjointOrder_two.adjointTableau_hasStageOrder
    radauIIA3Tableau_weights_ne_zero

/-- Sharpness of $C(2)$: `radauIA3Tableau` does not satisfy $C(3)$. -/
theorem not_radauIA3Tableau_hasStageOrder_three : ¬ radauIA3Tableau.HasStageOrder 3 := by
  intro h; have hD3 := h.adjointTableau_hasAdjointOrder radauIIA3Tableau_weights_ne_zero
  rw [radauIA3Tableau_def,
    radauIIA3Tableau.adjointTableau_adjointTableau radauIIA3Tableau_weights_ne_zero] at hD3
  exact not_radauIIA3Tableau_hasAdjointOrder_three hD3

/-- `radauIA3Tableau` satisfies Butcher's adjoint simplifying assumption $D(3)$. -/
theorem radauIA3Tableau_hasAdjointOrder_three : radauIA3Tableau.HasAdjointOrder 3 :=
  radauIIA3Tableau_hasStageOrder_three.adjointTableau_hasAdjointOrder
    radauIIA3Tableau_weights_ne_zero

/-- Sharpness of $D(3)$: `radauIA3Tableau` does not satisfy $D(4)$. -/
theorem not_radauIA3Tableau_hasAdjointOrder_four : ¬ radauIA3Tableau.HasAdjointOrder 4 := by
  intro h; have hC4 := h.adjointTableau_hasStageOrder radauIIA3Tableau_weights_ne_zero
  rw [radauIA3Tableau_def,
    radauIIA3Tableau.adjointTableau_adjointTableau radauIIA3Tableau_weights_ne_zero] at hC4
  exact not_radauIIA3Tableau_hasStageOrder_four hC4

/-- `radauIA3Tableau` is node-consistent (`c̄_i = ∑_j ā_{ij}`). -/
theorem radauIA3Tableau_isNodeConsistent : radauIA3Tableau.IsNodeConsistent :=
  radauIA3Tableau_hasStageOrder_two.isNodeConsistent (by omega)

/-- `radauIA3Tableau` satisfies the classical order-3 Butcher conditions. -/
theorem radauIA3Tableau_isOrderThree : radauIA3Tableau.IsOrderThree :=
  isOrderThree_of_hasStageOrder_two
    (radauIA3Tableau_hasQuadratureOrder_five.mono (by omega)) radauIA3Tableau_hasStageOrder_two

/-- The companion 3-point Radau IIA unit quadrature rule on `[0, 1]`. -/
@[expose] noncomputable def radauIIA3UnitRule : Quadrature.UnitRule 3 :=
  Quadrature.radauRightUnitRule 2

lemma radauIIA3UnitRule_def :
    radauIIA3UnitRule = ⟨radauIIA3Tableau.nodes, radauIIA3Tableau.weights⟩ := rfl

@[simp, grind =] lemma radauIIA3UnitRule_nodes :
    radauIIA3UnitRule.nodes = radauIIA3Tableau.nodes := rfl

@[simp, grind =] lemma radauIIA3UnitRule_weights :
    radauIIA3UnitRule.weights = radauIIA3Tableau.weights := rfl

/-- `radauIIA3UnitRule` is exact for all polynomials of degree at most `4`. -/
theorem radauIIA3UnitRule_isExactOfDegree_four : radauIIA3UnitRule.IsExactOfDegree 4 :=
  Quadrature.isExactOfDegree_radauRightUnitRule 2

/-- Every weight of `radauIIA3UnitRule` is strictly positive. -/
theorem radauIIA3UnitRule_isPositive : radauIIA3UnitRule.IsPositive :=
  Quadrature.isPositive_radauRightUnitRule 2

/-- Every node of `radauIIA3UnitRule` lies in `[0, 1]`. -/
theorem radauIIA3UnitRule_isInUnitInterval : radauIIA3UnitRule.IsInUnitInterval :=
  Quadrature.isInUnitInterval_radauRightUnitRule 2

/-- The `ℓ¹` weight norm of `radauIIA3UnitRule` equals `1`. -/
theorem radauIIA3UnitRule_weightNorm : radauIIA3UnitRule.weightNorm = 1 :=
  Quadrature.weightNorm_radauRightUnitRule 2

end RadauThreeStage
end ButcherTableau
