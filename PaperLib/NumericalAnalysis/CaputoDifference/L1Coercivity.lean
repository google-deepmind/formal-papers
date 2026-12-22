module

public import PaperLib.NumericalAnalysis.CaputoDifference.L1Weights
public import Mathlib.Data.Nat.Dist

/-!
# Kac–Murdock–Szegő Exponential Toeplitz Positivity and L1 Memory Coercivity

Proves positive definiteness of the Kac–Murdock–Szegő exponential Toeplitz matrix and unconditional
$\frac{1}{2}$-coercivity (with uniform sharpness) of the causal Lin–Xu L1 Caputo memory pairing on
real inner product spaces:
1. Unconditional Kac–Murdock–Szegő Cholesky sum-of-squares identity for the geometric kernel
   $r^{|k-j|}$ on real inner product spaces, strict positive definiteness of
   $M_{i,j}(\tau) = \mathrm{e}^{-|i-j|\tau}$ for $\tau > 0$, and boundary failure at $\tau = 0$,
   $n = 2$.
2. Integral representation of the symmetric L1 Toeplitz quadratic form against the Bernstein
   measure $\mu_\alpha$, yielding nonnegativity and strict positivity for nontrivial vectors.
3. Exact lower-triangular Toeplitz symmetrization, unconditional $\frac{1}{2}$-coercivity of causal
   L1 Caputo memory pairings and scaled differences, and uniform sharpness of $\frac{1}{2}$ across
   $\alpha \in (0, 1)$ at horizon $N = 1$.

## Main declarations

- `NumericalAnalysis.CaputoL1.expToeplitzMatrix`,
  `NumericalAnalysis.CaputoL1.sum_pow_natDist_inner_eq`,
  `NumericalAnalysis.CaputoL1.posDef_expToeplitzMatrix`,
  `NumericalAnalysis.CaputoL1.not_posDef_expToeplitzMatrix_zero`,
  `NumericalAnalysis.CaputoL1.sum_caputoL1Weight_natDist_inner_nonneg`,
  `NumericalAnalysis.CaputoL1.sum_caputoL1Weight_natDist_inner_pos_of_exists_ne_zero`:
  Kac–Murdock–Szegő sum-of-squares decomposition and symmetric L1 Toeplitz positivity.
- `NumericalAnalysis.CaputoL1.sum_lowerTriangular_caputoL1Weight_inner_eq`,
  `NumericalAnalysis.CaputoL1.half_sum_norm_sq_le_sum_caputoL1Weight_inner`,
  `NumericalAnalysis.CaputoL1.half_sum_norm_sub_sq_le_sum_caputoL1Weight_inner`,
  `NumericalAnalysis.CaputoL1.sum_inner_caputoL1Diff_ge`,
  `NumericalAnalysis.CaputoL1.not_forall_caputoL1_coercivity_gt_half`: lower-triangular
  symmetrization, L1 memory coercivity, and uniform sharpness of $\frac{1}{2}$.

## References

* Wenyuan Li, Anatoly Alikhanov, Yalchin Efendiev, Wing Tat Leung, *Partially Explicit Time
  Discretization for Nonlinear Time Fractional Diffusion Equations*, arXiv:2110.13248 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace NumericalAnalysis.CaputoL1

/-! ### Kac–Murdock–Szegő Sum-of-Squares Identity and Exponential Toeplitz Positivity -/

section ExponentialToeplitz

/-- Kac–Murdock–Szegő $n \times n$ real exponential Toeplitz matrix
$M_{i, j}(\tau) = \mathrm{e}^{-|i - j|\tau}$. -/
noncomputable def expToeplitzMatrix (τ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-(Nat.dist (i : ℕ) (j : ℕ) : ℝ) * τ)

/-- Definitional unfolding of `NumericalAnalysis.CaputoL1.expToeplitzMatrix`. -/
lemma expToeplitzMatrix_def (τ : ℝ) (n : ℕ) :
    expToeplitzMatrix τ n =
      Matrix.of fun (i j : Fin n) ↦ Real.exp (-(Nat.dist (i : ℕ) (j : ℕ) : ℝ) * τ) := by
  rw [expToeplitzMatrix]

@[simp, grind =] theorem expToeplitzMatrix_apply (τ : ℝ) {n : ℕ} (i j : Fin n) :
    expToeplitzMatrix τ n i j = Real.exp (-(Nat.dist (i : ℕ) (j : ℕ) : ℝ) * τ) := by
  rw [expToeplitzMatrix_def, Matrix.of_apply]

/-- `expToeplitzMatrix τ n` is symmetric for all $\tau \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem isSymm_expToeplitzMatrix (τ : ℝ) (n : ℕ) :
    (expToeplitzMatrix τ n).IsSymm := by
  ext i j
  simp [Nat.dist_comm]

/-- `expToeplitzMatrix τ n` is Hermitian for all $\tau \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem isHermitian_expToeplitzMatrix (τ : ℝ) (n : ℕ) :
    (expToeplitzMatrix τ n).IsHermitian := by
  simpa using isSymm_expToeplitzMatrix τ n

section InnerProductKMS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma kmsPartialSum_succ (r : ℝ) (w : ℕ → H) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1 + 1), r ^ (n + 1 - j) • w j) =
      r • (∑ j ∈ Finset.range (n + 1), r ^ (n - j) • w j) + w (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - j = n - j + 1 := by omega
  rw [hsub, pow_succ', smul_smul]

/-- **Kac–Murdock–Szegő Cholesky sum-of-squares identity**: on any real inner product space $H$,
for all $r \in \mathbb{R}$, $w : \mathbb{N} \to H$, and $N \in \mathbb{N}$,
$\sum_{k=0}^N \sum_{j=0}^N r^{|k-j|} \langle w_j, w_k \rangle_H =
(1 - r^2) \sum_{n=0}^{N-1} \|\sum_{j=0}^n r^{n-j} w_j\|_H^2 +
\|\sum_{j=0}^N r^{N-j} w_j\|_H^2$. -/
theorem sum_pow_natDist_inner_eq (r : ℝ) (w : ℕ → H) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ =
      (1 - r ^ 2) * ∑ n ∈ Finset.range N, ‖∑ j ∈ Finset.range (n + 1), r ^ (n - j) • w j‖ ^ 2 +
        ‖∑ j ∈ Finset.range (N + 1), r ^ (N - j) • w j‖ ^ 2 := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    let S : ℕ → H := fun n ↦ ∑ j ∈ Finset.range (n + 1), r ^ (n - j) • w j
    have ih' : ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ =
        (1 - r ^ 2) * ∑ n ∈ Finset.range N, ‖S n‖ ^ 2 + ‖S N‖ ^ 2 := ih
    change ∑ k ∈ Finset.range (N + 1 + 1), ∑ j ∈ Finset.range (N + 1 + 1),
        r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ =
      (1 - r ^ 2) * ∑ n ∈ Finset.range (N + 1), ‖S n‖ ^ 2 + ‖S (N + 1)‖ ^ 2
    have hS_rec : S (N + 1) = r • S N + w (N + 1) := kmsPartialSum_succ r w N
    have hnorm : ‖S (N + 1)‖ ^ 2 =
        r ^ 2 * ‖S N‖ ^ 2 + 2 * r * ⟪S N, w (N + 1)⟫_ℝ + ‖w (N + 1)‖ ^ 2 := by
      rw [hS_rec, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_left]
      simp only [conj_trivial]
      ring
    have hinner_S : r * ⟪S N, w (N + 1)⟫_ℝ =
        ∑ j ∈ Finset.range (N + 1), r ^ (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ := by
      dsimp only [S]
      rw [sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : N + 1 - j = N - j + 1 := by omega
      rw [inner_smul_left, conj_trivial, hsub, pow_succ']
      ring
    rw [Finset.sum_range_succ _ (N + 1)]
    have hsplit :
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 + 1),
            r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ =
          (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ) +
            ∑ k ∈ Finset.range (N + 1), r ^ (N + 1 - k) * ⟪w k, w (N + 1)⟫_ℝ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.sum_range_succ, Nat.dist_eq_sub_of_le (by omega : k ≤ N + 1), real_inner_comm]
    have hlast :
        ∑ j ∈ Finset.range (N + 1 + 1), r ^ Nat.dist (N + 1) j * ⟪w j, w (N + 1)⟫_ℝ =
          (∑ j ∈ Finset.range (N + 1), r ^ (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ) +
            ‖w (N + 1)‖ ^ 2 := by
      rw [Finset.sum_range_succ, Nat.dist_self, pow_zero, one_mul, real_inner_self_eq_norm_sq]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.dist_eq_sub_of_le_right (by omega : j ≤ N + 1)]
    rw [hsplit, hlast, ih', Finset.sum_range_succ (fun n ↦ ‖S n‖ ^ 2) N, hnorm]
    have hinner2 : 2 * r * ⟪S N, w (N + 1)⟫_ℝ =
        2 * ∑ j ∈ Finset.range (N + 1), r ^ (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ := by
      rw [mul_assoc, hinner_S]
    linarith

/-- Whenever $|r| \le 1$, the geometric Toeplitz quadratic form on $H$ is nonnegative. -/
theorem sum_pow_natDist_inner_nonneg {r : ℝ} (hr : |r| ≤ 1) (w : ℕ → H) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ := by
  have hr2 : r ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sum_pow_natDist_inner_eq]
  refine add_nonneg (mul_nonneg (by linarith) ?_) (sq_nonneg _)
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Whenever $|r| < 1$ and some $w_k \ne 0$ ($0 \le k \le N$), the geometric Toeplitz quadratic
form on $H$ is strictly positive. -/
theorem sum_pow_natDist_inner_pos_of_exists_ne_zero {r : ℝ} (hr : |r| < 1) (w : ℕ → H) (N : ℕ)
    (hw : ∃ k ∈ Finset.range (N + 1), w k ≠ 0) :
    0 < ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      r ^ Nat.dist k j * ⟪w j, w k⟫_ℝ := by
  have hr2 : r ^ 2 < 1 := by
    simpa [sq_abs] using pow_lt_pow_left₀ hr (abs_nonneg r) two_ne_zero
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hnn := sum_pow_natDist_inner_nonneg hr.le w N
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  symm at hzero
  rw [sum_pow_natDist_inner_eq] at hzero
  let S : ℕ → H := fun n ↦ ∑ j ∈ Finset.range (n + 1), r ^ (n - j) • w j
  change (1 - r ^ 2) * ∑ n ∈ Finset.range N, ‖S n‖ ^ 2 + ‖S N‖ ^ 2 = 0 at hzero
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, ‖S n‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSN_zero : S N = 0 := by
    have hsq : ‖S N‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖S N‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hS_zero : ∀ n ≤ N, S n = 0 := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact hSN_zero
    · have hsum_zero : ∑ m ∈ Finset.range N, ‖S m‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖S N‖]
      have hterm_zero : ‖S n‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_zero n
          (Finset.mem_range.mpr hlt)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm_zero)
  obtain ⟨k, hk_mem, hwk⟩ := hw
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
  rcases k with _ | m
  · have h0 : S 0 = w 0 := by simp [S]
    exact hwk (h0 ▸ hS_zero 0 (Nat.zero_le N))
  · have hrec : S (m + 1) = r • S m + w (m + 1) := kmsPartialSum_succ r w m
    rw [hS_zero (m + 1) hkN, hS_zero m (by omega), smul_zero, zero_add] at hrec
    exact hwk hrec.symm

end InnerProductKMS

/-- For every $\tau > 0$ and $n \in \mathbb{N}$, the exponential Toeplitz matrix
`expToeplitzMatrix τ n` is strictly positive definite. -/
theorem posDef_expToeplitzMatrix {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (expToeplitzMatrix τ n).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_expToeplitzMatrix τ n) fun x hx ↦ ?_
  rcases n with _ | N
  · exact False.elim (hx (Subsingleton.elim x 0))
  · let w : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then x ⟨k, hk⟩ else 0
    have hw : ∃ k ∈ Finset.range (N + 1), w k ≠ 0 := by
      have hex : ∃ i : Fin (N + 1), x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
      simp only [w, i.isLt, ↓reduceDIte]
      exact hi
    have hr : |Real.exp (-τ)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    have hpos := sum_pow_natDist_inner_pos_of_exists_ne_zero (H := ℝ) hr w N hw
    have hxw : ∀ i : Fin (N + 1), x i = w (i : ℕ) := fun i ↦ by
      simp only [w, i.isLt, ↓reduceDIte, Fin.eta]
    have heq : star x ⬝ᵥ (expToeplitzMatrix τ (N + 1) *ᵥ x) =
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (Real.exp (-τ)) ^ Nat.dist k j * ⟪w j, w k⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, expToeplitzMatrix_apply, Finset.mul_sum,
        hxw]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin (N + 1),
        w k * (Real.exp (-(Nat.dist k (j : ℕ) : ℝ) * τ) * w (j : ℕ)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun j ↦
        w k * (Real.exp (-(Nat.dist k j : ℝ) * τ) * w j))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, ← Real.exp_natCast_mul]
      have hexp : -(Nat.dist k j : ℝ) * τ = (Nat.dist k j : ℝ) * (-τ) := by ring
      rw [hexp]
      ring
    rwa [heq]

/-- Boundary sharpness at $\tau = 0$ and $n = 2$: `expToeplitzMatrix 0 2` is not positive
definite. -/
theorem not_posDef_expToeplitzMatrix_zero :
    ¬ (expToeplitzMatrix 0 2).PosDef := by
  intro hpos
  let x : Fin 2 → ℝ := ![1, -1]
  have hx : x ≠ 0 := by
    intro h
    have h0 : x 0 = 0 := congrFun h 0
    norm_num [x] at h0
  have hlt := hpos.dotProduct_mulVec_pos hx
  have hval : star x ⬝ᵥ (expToeplitzMatrix 0 2 *ᵥ x) = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, x, expToeplitzMatrix_apply]
  linarith

private lemma integrable_exp_neg_pow_mul_const (α : ℝ) (m : ℕ) (c : ℝ) :
    Integrable (fun τ : ℝ≥0 ↦ (Real.exp (-(τ : ℝ))) ^ m * c)
      (TauCeti.bernsteinMeasure (caputoL1Profile α)) := by
  refine Integrable.mul_const ?_ c
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun τ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos (Real.exp_pos _) _)]
  exact pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr τ.coe_nonneg))

section L1ToeplitzPositivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integral representation of the symmetric L1 Toeplitz quadratic form against the Bernstein
representing measure of `caputoL1Profile α`. -/
theorem sum_caputoL1Weight_natDist_inner_eq_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℕ → H) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ =
      ∫ τ : ℝ≥0,
        (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          (Real.exp (-(τ : ℝ))) ^ Nat.dist k j * ⟪w j, w k⟫_ℝ)
        ∂TauCeti.bernsteinMeasure (caputoL1Profile α) := by
  symm
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_exp_neg_pow_mul_const α (Nat.dist k j) ⟪w j, w k⟫_ℝ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    integrable_exp_neg_pow_mul_const α (Nat.dist k j) ⟪w j, w k⟫_ℝ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, caputoL1Weight_eq_integral_bernsteinMeasure hα0 hα1 (Nat.dist k j)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- For $\alpha \in (0, 1)$, the symmetric L1 Toeplitz quadratic form on any real inner product
space $H$ is nonnegative. -/
theorem sum_caputoL1Weight_natDist_inner_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℕ → H) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ := by
  rw [sum_caputoL1Weight_natDist_inner_eq_integral hα0 hα1 w N]
  refine integral_nonneg fun τ ↦ sum_pow_natDist_inner_nonneg ?_ w N
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr τ.coe_nonneg)

/-- For $\alpha \in (0, 1)$, the symmetric L1 Toeplitz quadratic form on $H$ is strictly positive
whenever at least one vector $w_k$ ($0 \le k \le N$) is nonzero. -/
theorem sum_caputoL1Weight_natDist_inner_pos_of_exists_ne_zero {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (w : ℕ → H) (N : ℕ)
    (hw : ∃ k ∈ Finset.range (N + 1), w k ≠ 0) :
    0 < ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ := by
  let μ := TauCeti.bernsteinMeasure (caputoL1Profile α)
  let Φ : ℝ≥0 → ℝ := fun τ ↦
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      (Real.exp (-(τ : ℝ))) ^ Nat.dist k j * ⟪w j, w k⟫_ℝ
  have hΦ_nn : ∀ τ : ℝ≥0, 0 ≤ Φ τ := fun τ ↦ by
    refine sum_pow_natDist_inner_nonneg ?_ w N
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr τ.coe_nonneg)
  have hΦ_int : Integrable Φ μ :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_exp_neg_pow_mul_const α (Nat.dist k j) ⟪w j, w k⟫_ℝ
  rw [sum_caputoL1Weight_natDist_inner_eq_integral hα0 hα1 w N]
  change 0 < ∫ τ, Φ τ ∂μ
  rw [integral_pos_iff_support_of_nonneg hΦ_nn hΦ_int]
  refine (bernsteinMeasure_caputoL1Profile_Ioi_pos hα0 hα1).trans_le (measure_mono fun τ hτ ↦ ?_)
  rw [Function.mem_support]
  refine (sum_pow_natDist_inner_pos_of_exists_ne_zero ?_ w N hw).ne'
  rw [abs_of_pos (Real.exp_pos _)]
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast mem_Ioi.mp hτ
  exact Real.exp_lt_one_iff.mpr (by linarith)

end L1ToeplitzPositivity

end ExponentialToeplitz

/-! ### Lower-Triangular L1 Memory Coercivity and Uniform Sharpness -/

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lower-triangular L1 Toeplitz symmetrization identity**: whenever $\alpha < 1$,
$\sum_{k=0}^N \sum_{j=0}^k b_{k-j}^{(\alpha)} \langle w_j, w_k \rangle_H =
\frac{1}{2} \sum_{k=0}^N \|w_k\|_H^2 +
\frac{1}{2} \sum_{k=0}^N \sum_{j=0}^N b_{|k-j|}^{(\alpha)} \langle w_j, w_k \rangle_H$. -/
theorem sum_lowerTriangular_caputoL1Weight_inner_eq {α : ℝ} (hα : α < 1)
    (w : ℕ → H) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
        caputoL1Weight α (k - j) * ⟪w j, w k⟫_ℝ =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖w k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ := by
  have hb0 : caputoL1Weight α 0 = 1 := caputoL1Weight_zero hα
  induction N with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.dist_self,
      hb0, one_mul, real_inner_self_eq_norm_sq]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), ih, Finset.sum_range_succ (fun k ↦ ‖w k‖ ^ 2) (N + 1)]
    have hrow :
        ∑ j ∈ Finset.range (N + 1 + 1), caputoL1Weight α (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ =
          (∑ j ∈ Finset.range (N + 1), caputoL1Weight α (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ) +
            ‖w (N + 1)‖ ^ 2 := by
      rw [Finset.sum_range_succ, Nat.sub_self, hb0, one_mul, real_inner_self_eq_norm_sq]
    have hsq_sum :
        ∑ k ∈ Finset.range (N + 1 + 1), ∑ j ∈ Finset.range (N + 1 + 1),
            caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ =
          (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ) +
            2 * (∑ j ∈ Finset.range (N + 1),
              caputoL1Weight α (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ) +
            ‖w (N + 1)‖ ^ 2 := by
      rw [Finset.sum_range_succ _ (N + 1)]
      have hcol :
          ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 + 1),
              caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ =
            (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
                caputoL1Weight α (Nat.dist k j) * ⟪w j, w k⟫_ℝ) +
              ∑ k ∈ Finset.range (N + 1),
                caputoL1Weight α (N + 1 - k) * ⟪w k, w (N + 1)⟫_ℝ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Finset.sum_range_succ, Nat.dist_eq_sub_of_le (by omega : k ≤ N + 1), real_inner_comm]
      have hlast :
          ∑ j ∈ Finset.range (N + 1 + 1),
              caputoL1Weight α (Nat.dist (N + 1) j) * ⟪w j, w (N + 1)⟫_ℝ =
            (∑ j ∈ Finset.range (N + 1),
                caputoL1Weight α (N + 1 - j) * ⟪w j, w (N + 1)⟫_ℝ) +
              ‖w (N + 1)‖ ^ 2 := by
        rw [Finset.sum_range_succ, Nat.dist_self, hb0, one_mul, real_inner_self_eq_norm_sq]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.dist_eq_sub_of_le_right (by omega : j ≤ N + 1)]
      rw [hcol, hlast]
      ring
    rw [hrow, hsq_sum]
    ring

/-- **Lower-triangular L1 Caputo memory coercivity**: for $\alpha \in (0, 1)$,
$\frac{1}{2} \sum_{k=0}^N \|w_k\|_H^2 \le
\sum_{k=0}^N \sum_{j=0}^k b_{k-j}^{(\alpha)} \langle w_j, w_k \rangle_H$. -/
theorem half_sum_norm_sq_le_sum_caputoL1Weight_inner {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℕ → H) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖w k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
        caputoL1Weight α (k - j) * ⟪w j, w k⟫_ℝ := by
  rw [sum_lowerTriangular_caputoL1Weight_inner_eq hα1 w N]
  have hnn := sum_caputoL1Weight_natDist_inner_nonneg hα0 hα1 w N
  linarith

/-- Increment form of L1 Caputo memory coercivity for $u^{j+1} - u^j$ ($\alpha \in (0, 1)$). -/
theorem half_sum_norm_sub_sq_le_sum_caputoL1Weight_inner {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : ℕ → H) (N : ℕ) :
    (1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖u (k + 1) - u k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
        caputoL1Weight α (k - j) * ⟪u (j + 1) - u j, u (k + 1) - u k⟫_ℝ :=
  half_sum_norm_sq_le_sum_caputoL1Weight_inner hα0 hα1 (fun k ↦ u (k + 1) - u k) N

/-- Inner product expansion of `caputoL1Diff` in the left argument. -/
@[grind =] theorem inner_caputoL1Diff_left (α dt : ℝ) (u : ℕ → H) (k : ℕ) (v : H) :
    ⟪caputoL1Diff α dt u k, v⟫_ℝ =
      (caputoL1Scale α dt)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), caputoL1Weight α (k - j) * ⟪u (j + 1) - u j, v⟫_ℝ := by
  rw [caputoL1Diff_def, inner_smul_left, conj_trivial, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, conj_trivial]

/-- Inner product expansion of `caputoL1Diff` in the right argument. -/
@[grind =] theorem inner_caputoL1Diff_right (α dt : ℝ) (v : H) (u : ℕ → H) (k : ℕ) :
    ⟪v, caputoL1Diff α dt u k⟫_ℝ =
      (caputoL1Scale α dt)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), caputoL1Weight α (k - j) * ⟪v, u (j + 1) - u j⟫_ℝ := by
  rw [real_inner_comm, inner_caputoL1Diff_left]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]

/-- **Scaled L1 Caputo difference dissipation bound**: for $\alpha \in (0, 1)$ and $\Delta t > 0$,
$\frac{1}{2\,\alpha_0(\alpha, \Delta t)} \sum_{k=0}^N \|u^{k+1} - u^k\|_H^2 \le
\sum_{k=0}^N \langle \delta_t^\alpha u^{k+1}, u^{k+1} - u^k \rangle_H$. -/
theorem sum_inner_caputoL1Diff_ge {α dt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hdt : 0 < dt)
    (u : ℕ → H) (N : ℕ) :
    (1 / (2 * caputoL1Scale α dt)) * ∑ k ∈ Finset.range (N + 1), ‖u (k + 1) - u k‖ ^ 2 ≤
      ∑ k ∈ Finset.range (N + 1), ⟪caputoL1Diff α dt u k, u (k + 1) - u k⟫_ℝ := by
  have hscale : 0 < caputoL1Scale α dt := caputoL1Scale_pos (by linarith) hdt
  simp_rw [inner_caputoL1Diff_left]
  rw [← Finset.mul_sum]
  have hcoerc := half_sum_norm_sub_sq_le_sum_caputoL1Weight_inner hα0 hα1 u N
  have hmul := mul_le_mul_of_nonneg_left hcoerc (inv_pos.mpr hscale).le
  have heq : (1 / (2 * caputoL1Scale α dt)) *
      ∑ k ∈ Finset.range (N + 1), ‖u (k + 1) - u k‖ ^ 2 =
    (caputoL1Scale α dt)⁻¹ *
      ((1 / 2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ‖u (k + 1) - u k‖ ^ 2) := by
    field_simp [hscale.ne']
  rwa [heq]

/-- **Uniform sharpness of the $\frac{1}{2}$ coercivity constant**: on any nontrivial real inner
product space $H$, no constant $c > \frac{1}{2}$ satisfies the lower-triangular L1 coercivity
inequality uniformly over $\alpha \in (0, 1)$ at horizon $N = 1$. -/
theorem not_forall_caputoL1_coercivity_gt_half [Nontrivial H] {c : ℝ} (hc : 1 / 2 < c) :
    ¬ ∀ α ∈ Ioo (0 : ℝ) 1, ∀ w : ℕ → H,
      c * ∑ k ∈ Finset.range (1 + 1), ‖w k‖ ^ 2 ≤
        ∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (k + 1),
          caputoL1Weight α (k - j) * ⟪w j, w k⟫_ℝ := by
  intro hall
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let w : ℕ → H := fun k ↦ if k = 0 then v else -v
  have hseq : ∀ m : ℕ, (2 : ℝ) ^ (1 - 1 / ((m : ℝ) + 2)) ≤ 3 - 2 * c := by
    intro m
    let αm : ℝ := 1 / ((m : ℝ) + 2)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hα0 : 0 < αm := div_pos one_pos (by linarith)
    have hα1 : αm < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hinst := hall αm ⟨hα0, hα1⟩ w
    have hlhs : c * ∑ k ∈ Finset.range (1 + 1), ‖w k‖ ^ 2 = (2 * c) * ‖v‖ ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, w,
        ↓reduceIte, one_ne_zero, norm_neg]
      ring
    have hrhs :
        ∑ k ∈ Finset.range (1 + 1), ∑ j ∈ Finset.range (k + 1),
            caputoL1Weight αm (k - j) * ⟪w j, w k⟫_ℝ =
          (3 - (2 : ℝ) ^ (1 - αm)) * ‖v‖ ^ 2 := by
      have hb0 : caputoL1Weight αm 0 = 1 := caputoL1Weight_zero hα1
      have hb1 : caputoL1Weight αm 1 = (2 : ℝ) ^ (1 - αm) - 1 := by
        rw [caputoL1Weight_def, Nat.cast_one, Real.one_rpow]
        norm_num
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_self, Nat.sub_zero, w, ↓reduceIte, one_ne_zero, inner_neg_right,
        norm_neg, real_inner_self_eq_norm_sq, hb0, hb1]
      ring
    rw [hlhs, hrhs] at hinst
    have hle : 2 * c ≤ 3 - (2 : ℝ) ^ (1 - αm) := le_of_mul_le_mul_right hinst hv_sq
    linarith
  have htend_inv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hshift := h.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun m ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have htend_pow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (1 - 1 / ((m : ℝ) + 2))) atTop (𝓝 2) := by
    have hexp : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htend_inv
    have hcont : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) (𝓝 1) (𝓝 2) := by
      simpa using ((by fun_prop : Continuous fun x : ℝ ↦ (2 : ℝ) ^ x).tendsto 1)
    exact hcont.comp hexp
  have hlim : (2 : ℝ) ≤ 3 - 2 * c :=
    le_of_tendsto htend_pow (Eventually.of_forall hseq)
  linarith

end Coercivity

end NumericalAnalysis.CaputoL1
