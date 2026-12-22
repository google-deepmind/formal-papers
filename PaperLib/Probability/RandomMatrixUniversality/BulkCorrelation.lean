module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Bulk Dyson Sine Kernel and Empirical Correlation Observables

Under standard Lean axioms, definitions and properties of Dyson's sine kernel `K_sin(x, y) = sinc
(π (x - y))`,
the `k`-point determinantal correlation `sineKernelCorrelation`, and the empirical rescaled
`k`-point correlation observable `empiricalCorrelationSum`.

Re-exported publicly by `PaperLib.Probability.RandomMatrixUniversality.BulkUniversality`.
-/

public section
noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Dyson sine kernel, kernel matrix, and determinantal correlations -/

/-- Dyson's sine kernel `K_sin(x, y) = sinc (π (x - y))`. -/
def sineKernel (x y : ℝ) : ℝ := Real.sinc (Real.pi * (x - y))

/-- Definitional expansion of `ProbabilityTheory.sineKernel`. -/
theorem sineKernel_def (x y : ℝ) : sineKernel x y = Real.sinc (Real.pi * (x - y)) := (rfl)

/-- On the diagonal `x = y`, Dyson's sine kernel evaluates to `1`. -/
@[simp, grind =] theorem sineKernel_self (x : ℝ) : sineKernel x x = 1 := by simp [sineKernel_def]

/-- Off-diagonal ratio formula `sin (π (x - y)) / (π (x - y))` for Dyson's sine kernel. -/
theorem sineKernel_of_ne {x y : ℝ} (hxy : x ≠ y) :
    sineKernel x y = Real.sin (Real.pi * (x - y)) / (Real.pi * (x - y)) := by
  rw [sineKernel_def, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hxy))]

/-- Dyson's sine kernel is symmetric in its two arguments. -/
theorem sineKernel_symm (x y : ℝ) : sineKernel x y = sineKernel y x := by
  rw [sineKernel_def, sineKernel_def, ← Real.sinc_neg]; congr 1; ring

/-- Dyson's sine kernel is invariant under simultaneous translation. -/
theorem sineKernel_translate (x y h : ℝ) : sineKernel (x + h) (y + h) = sineKernel x y := by
  simp [sineKernel_def]

/-- Dyson's sine kernel is uniformly bounded in absolute value by `1`. -/
theorem abs_sineKernel_le_one (x y : ℝ) : |sineKernel x y| ≤ 1 := Real.abs_sinc_le_one _

/-- Dyson's sine kernel is jointly continuous on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_sineKernel : Continuous (Function.uncurry sineKernel) := by
  rw [show Function.uncurry sineKernel = fun p : ℝ × ℝ ↦ Real.sinc (Real.pi * (p.1 - p.2)) from
    funext fun _ ↦ sineKernel_def _ _]
  exact Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))

/-- Dyson's sine kernel vanishes whenever `x - y` is a nonzero integer. -/
theorem sineKernel_eq_zero_of_sub_int {x y : ℝ} {m : ℤ} (hm : m ≠ 0) (hxy : x - y = m) :
    sineKernel x y = 0 := by
  rw [sineKernel_of_ne (sub_ne_zero.mp (hxy ▸ Int.cast_ne_zero.mpr hm)), hxy, mul_comm,
    Real.sin_int_mul_pi, zero_div]

/-- Dyson's sine kernel vanishes on all pairs of distinct integers. -/
theorem sineKernel_int_ne_zero {m n : ℤ} (hmn : m ≠ n) : sineKernel (m : ℝ) (n : ℝ) = 0 :=
  sineKernel_eq_zero_of_sub_int (sub_ne_zero.mpr hmn) (by push_cast; rfl)

/-- **Fourier integral representation** of Dyson's sine kernel on `[-1/2, 1/2]`. -/
theorem sineKernel_eq_intervalIntegral (x y : ℝ) :
    sineKernel x y = ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * (x - y) * t) := by
  by_cases hxy : x = y
  · subst hxy; simp [sineKernel_self]; norm_num
  · set c : ℝ := 2 * Real.pi * (x - y)
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (sub_ne_zero.mpr hxy)
    have hderiv : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ Real.sin (c * s) / c) (Real.cos (c * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using ((Real.hasDerivAt_sin (c * t)).comp t h1).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable _ _), sineKernel_of_ne hxy,
      show c * (1 / 2 : ℝ) = Real.pi * (x - y) by simp only [c]; ring,
      show c * (-1 / 2 : ℝ) = -(Real.pi * (x - y)) by simp only [c]; ring, Real.sin_neg]
    simp only [c]; field_simp [Real.pi_ne_zero, sub_ne_zero.mpr hxy]; ring

/-- The `k × k` real Dyson sine-kernel matrix `(K_sin(x_i, x_j))_{i, j}`. -/
def sineKernelMatrix (k : ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ sineKernel (x i) (x j)

/-- Definitional expansion of `ProbabilityTheory.sineKernelMatrix`. -/
theorem sineKernelMatrix_def (k : ℕ) (x : Fin k → ℝ) :
    sineKernelMatrix k x = Matrix.of fun i j ↦ sineKernel (x i) (x j) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.sineKernelMatrix`. -/
@[simp, grind =] theorem sineKernelMatrix_apply (k : ℕ) (x : Fin k → ℝ) (i j : Fin k) :
    sineKernelMatrix k x i j = sineKernel (x i) (x j) := by simp [sineKernelMatrix_def]

/-- The Dyson sine-kernel matrix is real symmetric (`IsHermitian`). -/
theorem isHermitian_sineKernelMatrix (k : ℕ) (x : Fin k → ℝ) :
    (sineKernelMatrix k x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, sineKernelMatrix_apply]
  exact sineKernel_symm (x j) (x i)

/-- **Positive semidefiniteness** of the Dyson sine-kernel matrix via its Fourier integral. -/
theorem posSemidef_sineKernelMatrix (k : ℕ) (x : Fin k → ℝ) :
    (sineKernelMatrix k x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_sineKernelMatrix k x, fun v ↦ ?_⟩
  have hint : ∀ i j : Fin k, IntervalIntegrable
      (fun t : ℝ ↦ v i * v j * Real.cos (2 * Real.pi * (x i - x j) * t)) volume (-1 / 2) (1 / 2) :=
    fun _ _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _
  have hquad : star v ⬝ᵥ (sineKernelMatrix k x).mulVec v =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        ((∑ i : Fin k, v i * Real.cos (2 * Real.pi * x i * t)) ^ 2 +
         (∑ i : Fin k, v i * Real.sin (2 * Real.pi * x i * t)) ^ 2) := by
    calc star v ⬝ᵥ (sineKernelMatrix k x).mulVec v
        = ∑ i : Fin k, ∑ j : Fin k, ∫ t in (-1 / 2 : ℝ)..(1 / 2),
            v i * v j * Real.cos (2 * Real.pi * (x i - x j) * t) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, sineKernelMatrix_apply,
            Finset.mul_sum, sineKernel_eq_intervalIntegral, intervalIntegral.integral_const_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∫ t in (-1 / 2 : ℝ)..(1 / 2),
            ∑ i : Fin k, ∑ j : Fin k, v i * v j * Real.cos (2 * Real.pi * (x i - x j) * t) := by
          simp_rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint _ j]
          exact (intervalIntegral.integral_finsetSum fun i _ ↦
            (by fun_prop : Continuous _).intervalIntegrable _ _).symm
      _ = _ := intervalIntegral.integral_congr fun t _ ↦ by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show 2 * Real.pi * (x i - x j) * t =
              2 * Real.pi * x i * t - 2 * Real.pi * x j * t by ring, Real.cos_sub]; ring
  rw [hquad]; exact intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity

/-- The `k`-point Dyson sine-kernel determinantal correlation `det (K_sin(x_i, x_j))_{i, j}`. -/
def sineKernelCorrelation (k : ℕ) (x : Fin k → ℝ) : ℝ := (sineKernelMatrix k x).det

/-- Definitional expansion of `ProbabilityTheory.sineKernelCorrelation`. -/
theorem sineKernelCorrelation_def (k : ℕ) (x : Fin k → ℝ) :
    sineKernelCorrelation k x = (sineKernelMatrix k x).det := (rfl)

/-- The `0`-point Dyson sine-kernel correlation equals `1`. -/
@[simp, grind =] theorem sineKernelCorrelation_zero (x : Fin 0 → ℝ) :
    sineKernelCorrelation 0 x = 1 := by simp [sineKernelCorrelation_def]

/-- The `1`-point Dyson sine-kernel correlation equals `1`. -/
@[simp, grind =] theorem sineKernelCorrelation_one (x : Fin 1 → ℝ) :
    sineKernelCorrelation 1 x = 1 := by
  rw [sineKernelCorrelation_def, Matrix.det_unique]; simp [Fin.default_eq_zero]

/-- Explicit `2`-point Dyson sine-kernel pair correlation `1 - K_sin(x_0, x_1)^2`. -/
theorem sineKernelCorrelation_two (x : Fin 2 → ℝ) :
    sineKernelCorrelation 2 x = 1 - sineKernel (x 0) (x 1) ^ 2 := by
  rw [sineKernelCorrelation_def, Matrix.det_fin_two]
  simp only [sineKernelMatrix_apply, sineKernel_self, one_mul, sineKernel_symm (x 1) (x 0), sq]

/-- **Quadratic bulk level repulsion**: `ρ_sin^(2)(x₀, x₀ + r) = (π² / 3) r² + O(r⁴)` as
`r → 0`. -/
theorem sineKernelCorrelation_two_isBigO_pow_four (x₀ : ℝ) :
    (fun r : ℝ ↦ sineKernelCorrelation 2 ![x₀, x₀ + r] - Real.pi ^ 2 / 3 * r ^ 2)
      =O[𝓝 (0 : ℝ)] (fun r : ℝ ↦ r ^ 4) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.pi ^ 4, Metric.eventually_nhds_iff.mpr
    ⟨Real.pi⁻¹, inv_pos.mpr Real.pi_pos, fun r hr ↦ ?_⟩⟩
  rw [Real.dist_eq, sub_zero] at hr
  set u : ℝ := Real.pi * r
  have hu : |u| ≤ 1 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_lt_mul_of_pos_left hr Real.pi_pos).le.trans (mul_inv_cancel₀ Real.pi_ne_zero).le
  have hsinc : |Real.sinc u - (1 - u ^ 2 / 6)| ≤ u ^ 4 / 100 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hdiv : Real.sinc u - (1 - u ^ 2 / 6) = (Real.sin u - (u - u ^ 3 / 6)) / u := by
        rw [Real.sinc_of_ne_zero hu0]; field_simp [hu0]
      rw [hdiv, abs_div, div_le_iff₀ (abs_pos.mpr hu0)]
      calc |Real.sin u - (u - u ^ 3 / 6)| ≤ |u| ^ 5 / 100 := Real.sin_bound hu
        _ = u ^ 4 / 100 * |u| := by
            rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, show |u| ^ 4 = u ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]; ring
  have hsum : |Real.sinc u + (1 - u ^ 2 / 6)| ≤ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    have h1 : |1 - u ^ 2 / 6| ≤ 1 :=
      abs_le.mpr ⟨by linarith [sq_nonneg u], by linarith [sq_nonneg u]⟩
    exact (abs_add_le _ _).trans (by linarith [Real.abs_sinc_le_one u])
  have hval : sineKernelCorrelation 2 ![x₀, x₀ + r] - Real.pi ^ 2 / 3 * r ^ 2 =
      -(u ^ 4 / 36) - (Real.sinc u - (1 - u ^ 2 / 6)) * (Real.sinc u + (1 - u ^ 2 / 6)) := by
    rw [sineKernelCorrelation_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
      sineKernel_def, show Real.pi * (x₀ - (x₀ + r)) = -u by simp only [u]; ring, Real.sinc_neg,
      show Real.pi ^ 2 / 3 * r ^ 2 = u ^ 2 / 3 by simp only [u]; ring]
    ring
  rw [hval, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)]
  calc |-(u ^ 4 / 36) - (Real.sinc u - (1 - u ^ 2 / 6)) * (Real.sinc u + (1 - u ^ 2 / 6))|
      ≤ |-(u ^ 4 / 36)| + |(Real.sinc u - (1 - u ^ 2 / 6)) * (Real.sinc u + (1 - u ^ 2 / 6))| :=
        abs_sub _ _
    _ = u ^ 4 / 36 + |Real.sinc u - (1 - u ^ 2 / 6)| * |Real.sinc u + (1 - u ^ 2 / 6)| := by
        rw [abs_neg, abs_of_nonneg (by positivity), abs_mul]
    _ ≤ u ^ 4 / 36 + u ^ 4 / 100 * 2 := by gcongr
    _ ≤ u ^ 4 := by nlinarith [pow_nonneg (sq_nonneg u) 2]
    _ = Real.pi ^ 4 * r ^ 4 := by simp only [u, mul_pow]

/-- Every `k`-point Dyson sine-kernel correlation is nonnegative. -/
theorem sineKernelCorrelation_nonneg (k : ℕ) (x : Fin k → ℝ) : 0 ≤ sineKernelCorrelation k x :=
  (posSemidef_sineKernelMatrix k x).det_nonneg

/-- Every `k`-point Dyson sine-kernel correlation is bounded above by `1`. -/
theorem sineKernelCorrelation_le_one (k : ℕ) (x : Fin k → ℝ) : sineKernelCorrelation k x ≤ 1 := by
  have hle := (posSemidef_sineKernelMatrix k x).det_le_trace_div_card_pow
  rw [show (sineKernelMatrix k x).trace = (k : ℝ) by simp [Matrix.trace], Fintype.card_fin] at hle
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rwa [div_self (Nat.cast_ne_zero.mpr hk), one_pow] at hle

/-- **Pauli exclusion.** Whenever two coordinates coincide, `sineKernelCorrelation k x = 0`. -/
theorem sineKernelCorrelation_eq_zero_of_eq {k : ℕ} {x : Fin k → ℝ} {i j : Fin k}
    (hij : i ≠ j) (hxy : x i = x j) : sineKernelCorrelation k x = 0 := by
  rw [sineKernelCorrelation_def]; exact Matrix.det_zero_of_row_eq hij (funext fun l ↦ by simp [hxy])

/-- The `k`-point sine-kernel correlation is invariant under simultaneous translation. -/
theorem sineKernelCorrelation_translate (k : ℕ) (x : Fin k → ℝ) (h : ℝ) :
    sineKernelCorrelation k (fun r ↦ x r + h) = sineKernelCorrelation k x := by
  simp only [sineKernelCorrelation_def]; congr 1; ext i j; exact sineKernel_translate (x i) (x j) h

/-- The `k`-point sine-kernel correlation is symmetric under permutations of its arguments. -/
theorem sineKernelCorrelation_comp_equiv (k : ℕ) (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    sineKernelCorrelation k (x ∘ σ) = sineKernelCorrelation k x := by
  rw [sineKernelCorrelation_def, sineKernelCorrelation_def,
    show sineKernelMatrix k (x ∘ σ) = (sineKernelMatrix k x).submatrix σ σ by ext i j; simp,
    Matrix.det_submatrix_equiv_self]

/-- The `k`-point Dyson sine-kernel correlation function is continuous on `ℝ^k`. -/
@[fun_prop] theorem continuous_sineKernelCorrelation (k : ℕ) :
    Continuous (sineKernelCorrelation k) := by
  have hmat : Continuous (sineKernelMatrix k) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      rw [show (fun a : Fin k → ℝ ↦ sineKernelMatrix k a i j) =
          Function.uncurry sineKernel ∘ fun a : Fin k → ℝ ↦ (a i, a j) from funext fun _ ↦ by simp]
      exact continuous_sineKernel.comp ((continuous_apply i).prodMk (continuous_apply j))
  exact hmat.matrix_det

/-- For continuous compactly supported `O`, `O * ρ_sin^(k)` is Lebesgue integrable on `ℝ^k`. -/
theorem integrable_mul_sineKernelCorrelation {k : ℕ} {O : (Fin k → ℝ) → ℝ}
    (hO_cont : Continuous O) (hO_supp : HasCompactSupport O) :
    Integrable (fun x : Fin k → ℝ ↦ O x * sineKernelCorrelation k x) volume :=
  (hO_cont.mul (continuous_sineKernelCorrelation k)).integrable_of_hasCompactSupport
    hO_supp.mul_right

/-! ### Empirical rescaled correlation observables -/

/-- Empirical rescaled `k`-point correlation observable `𝒮_k(A; E, ρ, O)` summed over all
injective `k`-tuples `Fin k ↪ Fin N` of eigenvalues of a Hermitian matrix `A`. -/
def empiricalCorrelationSum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : ℕ) (E ρ : ℝ) (O : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ f : Fin k ↪ Fin N, O fun r ↦
    (N : ℝ) * ρ * (hA.eigenvalues₀ ((f r).cast (Fintype.card_fin N).symm) - E)

/-- Definitional expansion of `ProbabilityTheory.empiricalCorrelationSum`. -/
theorem empiricalCorrelationSum_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : ℕ) (E ρ : ℝ) (O : (Fin k → ℝ) → ℝ) :
    empiricalCorrelationSum A hA k E ρ O =
      ∑ f : Fin k ↪ Fin N, O fun r ↦
        (N : ℝ) * ρ * (hA.eigenvalues₀ ((f r).cast (Fintype.card_fin N).symm) - E) := (rfl)

/-- For `k = 1`, `empiricalCorrelationSum` reduces to a single sum over all `N` eigenvalues. -/
theorem empiricalCorrelationSum_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (O : (Fin 1 → ℝ) → ℝ) :
    empiricalCorrelationSum A hA 1 E ρ O =
      ∑ j : Fin N, O fun _ ↦
        (N : ℝ) * ρ * (hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E) := by
  rw [empiricalCorrelationSum_def]
  let e : (Fin 1 ↪ Fin N) ≃ Fin N :=
    ⟨fun f ↦ f 0, fun j ↦ ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩,
      fun f ↦ by ext r; rw [Fin.eq_zero r]; rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv e _ _ fun f ↦ congr_arg O (funext fun r ↦ by rw [Fin.eq_zero r]; rfl)

/-- For `k = 2`, `empiricalCorrelationSum` reduces to a double sum over distinct index pairs. -/
theorem empiricalCorrelationSum_two {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (O : (Fin 2 → ℝ) → ℝ) :
    empiricalCorrelationSum A hA 2 E ρ O =
      ∑ p : Fin N, ∑ q ∈ Finset.univ.erase p,
        O ![(N : ℝ) * ρ * (hA.eigenvalues₀ (p.cast (Fintype.card_fin N).symm) - E),
            (N : ℝ) * ρ * (hA.eigenvalues₀ (q.cast (Fintype.card_fin N).symm) - E)] := by
  rw [empiricalCorrelationSum_def]
  let e : (Fin 2 ↪ Fin N) ≃ {pq : Fin N × Fin N // pq.1 ≠ pq.2} :=
    ⟨fun f ↦ ⟨(f 0, f 1), f.injective.ne (by decide)⟩,
      fun pq ↦ ⟨![pq.val.1, pq.val.2], fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [pq.property, pq.property.symm]⟩,
      fun f ↦ by ext r; fin_cases r <;> rfl, fun pq ↦ by ext <;> rfl⟩
  let F : Fin N × Fin N → ℝ := fun pq ↦
    O ![(N : ℝ) * ρ * (hA.eigenvalues₀ (pq.1.cast (Fintype.card_fin N).symm) - E),
        (N : ℝ) * ρ * (hA.eigenvalues₀ (pq.2.cast (Fintype.card_fin N).symm) - E)]
  rw [Fintype.sum_equiv e _ (fun pq ↦ F pq.val) fun f ↦ by
      dsimp only [F, e]; congr 1; ext r; fin_cases r <;> rfl,
    ← Finset.sum_subtype (Finset.univ.filter fun pq : Fin N × Fin N ↦ pq.1 ≠ pq.2)
      (fun _ ↦ by simp), Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext q; simp [ne_comm]) fun _ _ ↦ rfl

/-- At zero density scale `ρ = 0`, `empiricalCorrelationSum` evaluates to
`(card (Fin k ↪ Fin N)) * O 0`. -/
@[simp, grind =] theorem empiricalCorrelationSum_zero_scale {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (k : ℕ) (E : ℝ) (O : (Fin k → ℝ) → ℝ) :
    empiricalCorrelationSum A hA k E 0 O = (Fintype.card (Fin k ↪ Fin N) : ℝ) * O 0 := by
  simp [empiricalCorrelationSum_def, show (fun _ : Fin k ↦ (0 : ℝ)) = 0 from rfl]

/-- Translating `O` by `h` shifts the reference energy `E` by `-h / (N * ρ)` when `N * ρ ≠ 0`. -/
theorem empiricalCorrelationSum_translate_test {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.IsHermitian) (k : ℕ) {E ρ : ℝ} (hNρ : (N : ℝ) * ρ ≠ 0) (h : ℝ)
    (O : (Fin k → ℝ) → ℝ) :
    empiricalCorrelationSum A hA k E ρ (fun x ↦ O fun r ↦ x r + h) =
      empiricalCorrelationSum A hA k (E - h / ((N : ℝ) * ρ)) ρ O := by
  rw [empiricalCorrelationSum_def, empiricalCorrelationSum_def]
  refine Finset.sum_congr rfl fun f _ ↦ congr_arg O (funext fun r ↦ ?_)
  rw [sub_sub_eq_add_sub, mul_sub, mul_add, mul_div_cancel₀ _ hNρ]; ring

/-- Uniform deterministic bound on `|empiricalCorrelationSum A hA k E ρ O|`. -/
theorem abs_empiricalCorrelationSum_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (k : ℕ) (E ρ : ℝ) {O : (Fin k → ℝ) → ℝ} {M : ℝ} (hM : ∀ x, |O x| ≤ M) :
    |empiricalCorrelationSum A hA k E ρ O| ≤ (Fintype.card (Fin k ↪ Fin N) : ℝ) * M := by
  rw [empiricalCorrelationSum_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ hM _).trans (by simp))

/-- For measurable Hermitian `H` on a finite measure space and `O ∈ C_c(ℝ^k)`,
`empiricalCorrelationSum` is integrable. -/
theorem integrable_empiricalCorrelationSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (k : ℕ) (E ρ : ℝ) {O : (Fin k → ℝ) → ℝ} (hO_cont : Continuous O)
    (hO_supp : HasCompactSupport O) :
    Integrable (fun ω ↦ empiricalCorrelationSum (H ω) (hH ω) k E ρ O) P := by
  obtain ⟨M, hM⟩ := hO_cont.bounded_above_of_compact_support hO_supp
  have h2 : Measurable (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hmeas).subtype_mk
  have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      empiricalCorrelationSum A.val A.property k E ρ O) := by
          simp_rw [empiricalCorrelationSum_def]; fun_prop
  refine Integrable.of_bound (hcont.measurable.comp h2).aestronglyMeasurable
    ((Fintype.card (Fin k ↪ Fin N) : ℝ) * M) (ae_of_all P fun ω ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_empiricalCorrelationSum_le (H ω) (hH ω) k E ρ
    (fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

end ProbabilityTheory

end
end
