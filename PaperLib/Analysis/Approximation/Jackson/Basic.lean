module

public import PaperLib.Analysis.Fourier.Modulus
public import PaperLib.Analysis.Fourier.Summability.Kernels
public import PaperLib.Analysis.Normed.BestApproximation

/-!
# Trigonometric Polynomial Subspaces, Jackson Kernel, and Best Uniform Approximation

Complex trigonometric polynomial subspaces `trigPolySubspace T N` on `AddCircle T`, the Fejér
$L^2$-normalization constant and fourth-power Jackson kernel (`jacksonNormConst`,
`circleJacksonKernel`), periodic lifts (`liftPeriodic`), real-valued cosines (`trigCosine`),
Riesz interpolation nodes and weights (`rieszNode`, `rieszWeight`), best uniform trigonometric
approximation error (`bestTrigError`), the Jackson singular integral operator
(`circleJacksonMean`), and finite-dimensional `(2 * N + 1)`-basis and proximinality theory.

## Main declarations

* `AddCircle.trigPolySubspace`, `AddCircle.fourier_mem_trigPolySubspace`,
  `AddCircle.one_mem_trigPolySubspace`, `AddCircle.trigPolySubspace_mono`,
  `AddCircle.mul_mem_trigPolySubspace`: degree-`≤ N` complex trigonometric polynomials.
* `AddCircle.jacksonNormConst`, `AddCircle.circleJacksonKernel`,
  `AddCircle.circleFejerKernel_mem_trigPolySubspace`,
  `AddCircle.circleJacksonKernel_mem_trigPolySubspace`: Fejér $L^2$ constant and Jackson kernel.
* `AddCircle.liftPeriodic`, `AddCircle.trigCosine`, `AddCircle.rieszNode`,
  `AddCircle.rieszWeight`, `AddCircle.finEquivIcc`: periodic lifts, cosine extremal, Riesz nodes
  and weights, and symmetric index bijection.
* `AddCircle.bestTrigError`, `AddCircle.circleJacksonMean`: best uniform trigonometric error and
  Jackson singular integral operator.
* `AddCircle.linearIndependent_fourier_Icc`, `AddCircle.trigPolyBasis`,
  `AddCircle.trigPolyEquivFin`, `AddCircle.instFiniteDimensionalTrigPolySubspace`,
  `AddCircle.finrank_trigPolySubspace`, `AddCircle.isProximinal_trigPolySubspace`,
  `AddCircle.exists_mem_trigPolySubspace_norm_sub_eq`, `AddCircle.bestTrigError_sub_eq_of_mem`,
  `AddCircle.bestTrigError_add_le`: linear independence, dimension `2 * N + 1`, and attainment of
  best uniform trigonometric approximants.
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped Finset Real

namespace AddCircle

section TrigPolyGeneral

/-- Complex trigonometric polynomial subspace of degree `≤ N` on `AddCircle T`. -/
def trigPolySubspace (T : ℝ) (N : ℕ) : Submodule ℂ C(AddCircle T, ℂ) :=
  Submodule.span ℂ ((fun k : ℤ ↦ fourier (T := T) k) '' (Finset.Icc (-(N : ℤ)) N : Set ℤ))

/-- Definitional equation for `AddCircle.trigPolySubspace`. -/
theorem trigPolySubspace_def (T : ℝ) (N : ℕ) : trigPolySubspace T N =
    Submodule.span ℂ ((fun k : ℤ ↦ fourier (T := T) k) '' (Finset.Icc (-(N : ℤ)) N : Set ℤ)) :=
  by rfl

/-- Every Fourier mode `fourier k` with `|k| ≤ N` belongs to `trigPolySubspace T N`. -/
theorem fourier_mem_trigPolySubspace {T : ℝ} {N : ℕ} {k : ℤ} (hk : |k| ≤ (N : ℤ)) :
    fourier (T := T) k ∈ trigPolySubspace T N :=
  Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hk)), rfl⟩

/-- Constant functions belong to `trigPolySubspace T N` for every `N : ℕ`. -/
theorem one_mem_trigPolySubspace (T : ℝ) (N : ℕ) :
    (1 : C(AddCircle T, ℂ)) ∈ trigPolySubspace T N := by
  convert fourier_mem_trigPolySubspace (T := T) (N := N) (k := 0) (by simp)
  ext x; exact fourier_zero.symm

/-- Monotonicity of `trigPolySubspace T` in the degree bound `N`. -/
theorem trigPolySubspace_mono {T : ℝ} {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    trigPolySubspace T N₁ ≤ trigPolySubspace T N₂ :=
  Submodule.span_mono (Set.image_mono fun _ hk ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; exact ⟨by omega, by omega⟩)

/-- Pointwise multiplication maps `trigPolySubspace T M × trigPolySubspace T N` into
`trigPolySubspace T (M + N)`. -/
theorem mul_mem_trigPolySubspace {T : ℝ} {M N : ℕ} {u v : C(AddCircle T, ℂ)}
    (hu : u ∈ trigPolySubspace T M) (hv : v ∈ trigPolySubspace T N) :
    u * v ∈ trigPolySubspace T (M + N) := by
  induction hu using Submodule.span_induction with
  | mem _ hf =>
    rcases hf with ⟨j, hj, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hj
    induction hv using Submodule.span_induction with
    | mem _ hg =>
      rcases hg with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_Icc] at hk
      rw [show fourier j * fourier k = fourier (T := T) (j + k) by ext x; exact fourier_add.symm]
      exact fourier_mem_trigPolySubspace (abs_le.mpr ⟨by omega, by omega⟩)
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- The Fejér $L^2$-normalization constant `c_m = (2 * m ^ 2 + 1) / (3 * m)` (`0` at `m = 0`). -/
def jacksonNormConst (m : ℕ) : ℝ := (2 * (m : ℝ) ^ 2 + 1) / (3 * (m : ℝ))

/-- Definitional equation for `AddCircle.jacksonNormConst`. -/
theorem jacksonNormConst_def (m : ℕ) :
    jacksonNormConst m = (2 * (m : ℝ) ^ 2 + 1) / (3 * (m : ℝ)) := by rfl

@[simp, grind =] theorem jacksonNormConst_zero : jacksonNormConst 0 = 0 := by
  simp [jacksonNormConst]

@[simp, grind =] theorem jacksonNormConst_one : jacksonNormConst 1 = 1 := by
  norm_num [jacksonNormConst]

/-- Strict positivity `0 < jacksonNormConst m` for `1 ≤ m`. -/
theorem jacksonNormConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < jacksonNormConst m := by
  rw [jacksonNormConst_def]; have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-- The period-`T` **Jackson kernel** `J_m^T(u) = c_m⁻¹ * (F_m^T(u)) ^ 2` (`0` at `m = 0`). -/
def circleJacksonKernel {T : ℝ} (m : ℕ) (u : AddCircle T) : ℂ :=
  if m = 0 then 0 else ((jacksonNormConst m)⁻¹ : ℂ) * (circleFejerKernel m u) ^ 2

/-- Definitional equation for `AddCircle.circleJacksonKernel`. -/
theorem circleJacksonKernel_def {T : ℝ} (m : ℕ) : circleJacksonKernel (T := T) m =
    fun u ↦ if m = 0 then 0 else ((jacksonNormConst m)⁻¹ : ℂ) * (circleFejerKernel m u) ^ 2 :=
  by rfl

/-- Pointwise evaluation of `AddCircle.circleJacksonKernel`. -/
@[grind =] theorem circleJacksonKernel_apply {T : ℝ} (m : ℕ) (u : AddCircle T) :
    circleJacksonKernel m u =
      if m = 0 then 0 else ((jacksonNormConst m)⁻¹ : ℂ) * (circleFejerKernel m u) ^ 2 := by rfl

/-- Evaluation of `circleJacksonKernel m` for `1 ≤ m`. -/
theorem circleJacksonKernel_of_one_le {T : ℝ} {m : ℕ} (hm : 1 ≤ m) (u : AddCircle T) :
    circleJacksonKernel m u = ((jacksonNormConst m)⁻¹ : ℂ) * (circleFejerKernel m u) ^ 2 := by
  simp [circleJacksonKernel, Nat.ne_of_gt hm]

@[simp, grind =] theorem circleJacksonKernel_zero_left {T : ℝ} (u : AddCircle T) :
    circleJacksonKernel 0 u = 0 := by simp [circleJacksonKernel]

@[simp, grind =] theorem circleJacksonKernel_one_left {T : ℝ} (u : AddCircle T) :
    circleJacksonKernel 1 u = 1 := by simp [circleJacksonKernel]

/-- Continuity of `AddCircle.circleJacksonKernel m` on `AddCircle T`. -/
@[fun_prop] theorem continuous_circleJacksonKernel {T : ℝ} (m : ℕ) :
    Continuous (circleJacksonKernel (T := T) m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [funext circleJacksonKernel_zero_left]; exact continuous_zero
  · rw [funext (circleJacksonKernel_of_one_le (T := T) (Nat.one_le_iff_ne_zero.mpr hm))]
    exact continuous_const.mul ((continuous_circleFejerKernel m).pow 2)

/-- Evenness of `AddCircle.circleJacksonKernel`. -/
@[simp, grind =] theorem circleJacksonKernel_neg {T : ℝ} (m : ℕ) (u : AddCircle T) :
    circleJacksonKernel m (-u) = circleJacksonKernel m u := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have h1 := Nat.one_le_iff_ne_zero.mpr hm
  rw [circleJacksonKernel_of_one_le h1, circleJacksonKernel_of_one_le h1, circleFejerKernel_neg]

/-- Real-valuedness of `AddCircle.circleJacksonKernel`. -/
@[simp, grind =] theorem circleJacksonKernel_im {T : ℝ} (m : ℕ) (u : AddCircle T) :
    (circleJacksonKernel m u).im = 0 := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rw [circleJacksonKernel_of_one_le (Nat.one_le_iff_ne_zero.mpr hm),
    ← ofReal_re_circleFejerKernel m u, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Coercion of `(circleJacksonKernel m u).re` recovers `circleJacksonKernel m u`. -/
theorem ofReal_re_circleJacksonKernel {T : ℝ} (m : ℕ) (u : AddCircle T) :
    ((circleJacksonKernel m u).re : ℂ) = circleJacksonKernel m u :=
  Complex.ext rfl (circleJacksonKernel_im m u).symm

/-- Nonnegativity `0 ≤ (circleJacksonKernel m u).re` on `AddCircle T`. -/
theorem circleJacksonKernel_re_nonneg {T : ℝ} (m : ℕ) (u : AddCircle T) :
    0 ≤ (circleJacksonKernel m u).re := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have h1 := Nat.one_le_iff_ne_zero.mpr hm
  rw [circleJacksonKernel_of_one_le h1, ← ofReal_re_circleFejerKernel m u,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (inv_nonneg.mpr (jacksonNormConst_pos h1).le) (sq_nonneg _)

/-- Norm of `circleJacksonKernel m u` equals its real part. -/
theorem norm_circleJacksonKernel {T : ℝ} (m : ℕ) (u : AddCircle T) :
    ‖circleJacksonKernel m u‖ = (circleJacksonKernel m u).re := by
  conv_lhs => rw [← ofReal_re_circleJacksonKernel m u]
  rw [Complex.norm_real, Real.norm_of_nonneg (circleJacksonKernel_re_nonneg m u)]

/-- For `1 ≤ m`, `circleFejerKernel m` belongs to `trigPolySubspace T (m - 1)`. -/
theorem circleFejerKernel_mem_trigPolySubspace {T : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (⟨circleFejerKernel m, continuous_circleFejerKernel m⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T (m - 1) := by
  rw [show (⟨circleFejerKernel m, continuous_circleFejerKernel m⟩ : C(AddCircle T, ℂ)) =
      ∑ k ∈ Finset.Ioo (-(m : ℤ)) m, ((1 - |(k : ℝ)| / m : ℝ) : ℂ) • fourier (T := T) k by
    ext x; rw [ContinuousMap.coe_mk, circleFejerKernel_def, FunLike.coe_sum, Finset.sum_apply]
    simp [smul_eq_mul]]
  refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  rw [Finset.mem_Ioo] at hk; exact fourier_mem_trigPolySubspace (abs_le.mpr ⟨by omega, by omega⟩)

/-- For `1 ≤ m`, the bundled Jackson kernel belongs to `trigPolySubspace T (2 * m - 2)`. -/
theorem circleJacksonKernel_mem_trigPolySubspace {T : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (⟨circleJacksonKernel m, continuous_circleJacksonKernel m⟩ : C(AddCircle T, ℂ)) ∈
      trigPolySubspace T (2 * m - 2) := by
  set F : C(AddCircle T, ℂ) := ⟨circleFejerKernel m, continuous_circleFejerKernel m⟩
  rw [show (⟨circleJacksonKernel m, continuous_circleJacksonKernel m⟩ : C(AddCircle T, ℂ)) =
      ((jacksonNormConst m)⁻¹ : ℂ) • (F * F) by
        ext u; simp [F, circleJacksonKernel_of_one_le hm, sq],
    show 2 * m - 2 = (m - 1) + (m - 1) by omega]
  exact Submodule.smul_mem _ _ (mul_mem_trigPolySubspace
    (circleFejerKernel_mem_trigPolySubspace hm) (circleFejerKernel_mem_trigPolySubspace hm))

/-- Continuous quotient lift `C(AddCircle T, ℂ)` of a `T`-periodic continuous map `G : ℝ → ℂ`. -/
def liftPeriodic {T : ℝ} (G : ℝ → ℂ) (hper : Function.Periodic G T) (hcont : Continuous G) :
    C(AddCircle T, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩

/-- Definitional equation for `AddCircle.liftPeriodic`. -/
theorem liftPeriodic_def {T : ℝ} (G : ℝ → ℂ) (hper : Function.Periodic G T) (hcont : Continuous G) :
    liftPeriodic (T := T) G hper hcont = ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩ := by rfl

@[simp, grind =] theorem liftPeriodic_coe {T : ℝ} (G : ℝ → ℂ) (hper : Function.Periodic G T)
    (hcont : Continuous G) (x : ℝ) :
    liftPeriodic (T := T) G hper hcont (x : AddCircle T) = G x := by rfl

/-- Real-valued degree-`N` cosine polynomial `C_N(x̄) = cos(2 * π * N * x / T)`. -/
def trigCosine (T : ℝ) (N : ℕ) : C(AddCircle T, ℂ) :=
  ((1 / 2 : ℝ) : ℂ) • (fourier (T := T) N + fourier (T := T) (-(N : ℤ)))

/-- Definitional equation for `AddCircle.trigCosine`. -/
theorem trigCosine_def (T : ℝ) (N : ℕ) :
    trigCosine T N = ((1 / 2 : ℝ) : ℂ) • (fourier (T := T) N + fourier (T := T) (-(N : ℤ))) :=
  by rfl

@[simp, grind =] theorem trigCosine_coe {T : ℝ} (N : ℕ) (x : ℝ) :
    trigCosine T N (x : AddCircle T) = (Real.cos (2 * Real.pi * (N : ℝ) * x / T) : ℂ) := by
  rw [trigCosine_def, smul_apply, add_apply,
    fourier_coe_apply, fourier_coe_apply]
  set θ : ℂ := ((2 * Real.pi * (N : ℝ) * x / T : ℝ) : ℂ)
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((N : ℕ) : ℤ) * x / T = θ * Complex.I by
        dsimp only [θ]; push_cast; ring,
      show 2 * (Real.pi : ℂ) * Complex.I * ((-(N : ℤ) : ℤ) : ℂ) * x / T = -(θ * Complex.I) by
        dsimp only [θ]; push_cast; ring,
      Complex.ofReal_cos, show (((2 * Real.pi * (N : ℝ) * x / T : ℝ) : ℂ)) = θ from rfl,
      Complex.cos, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      neg_mul]
  ring

/-- `trigCosine T N` belongs to `trigPolySubspace T N`. -/
theorem trigCosine_mem_trigPolySubspace {T : ℝ} (N : ℕ) : trigCosine T N ∈ trigPolySubspace T N :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (fourier_mem_trigPolySubspace (by simp))
    (fourier_mem_trigPolySubspace (by simp)))

/-- The `m`-th **Riesz interpolation shift node** `y_m = (2 * m + 1) * T / (4 * N)` on `ℝ`. -/
def rieszNode (T : ℝ) (N m : ℕ) : ℝ := (2 * (m : ℝ) + 1) * T / (4 * (N : ℝ))

/-- Definitional equation for `AddCircle.rieszNode`. -/
theorem rieszNode_def (T : ℝ) (N m : ℕ) :
    rieszNode T N m = (2 * (m : ℝ) + 1) * T / (4 * (N : ℝ)) := by rfl

/-- The `m`-th **alternating Riesz weight**
`w_m = (-1) ^ m / (4 * N * sin ((2 * m + 1) * π / (4 * N)) ^ 2)`. -/
def rieszWeight (N m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m / (4 * (N : ℝ) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (N : ℝ))) ^ 2)

/-- Definitional equation for `AddCircle.rieszWeight`. -/
theorem rieszWeight_def (N m : ℕ) : rieszWeight N m = (-1 : ℝ) ^ m /
    (4 * (N : ℝ) * Real.sin ((2 * (m : ℝ) + 1) * Real.pi / (4 * (N : ℝ))) ^ 2) := by rfl

/-- Explicit bijection `Fin (2 * N + 1) ≃ Finset.Icc (-(N : ℤ)) N` sending `i ↦ i - N`. -/
def finEquivIcc (N : ℕ) : Fin (2 * N + 1) ≃ Finset.Icc (-(N : ℤ)) N where
  toFun i := ⟨(i.val : ℤ) - N, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun k := ⟨(k.val + N).toNat, by have := Finset.mem_Icc.mp k.property; omega⟩
  left_inv i := by ext; simp
  right_inv k := by have := Finset.mem_Icc.mp k.property; ext; simp; omega

@[simp, grind =] theorem coe_finEquivIcc (N : ℕ) (i : Fin (2 * N + 1)) :
    (finEquivIcc N i).val = (i.val : ℤ) - N := by rfl

@[simp, grind =] theorem val_finEquivIcc_symm (N : ℕ) (k : Finset.Icc (-(N : ℤ)) N) :
    ((finEquivIcc N).symm k).val = (k.val + N).toNat := by rfl

end TrigPolyGeneral

section TrigPolyNormed

variable {T : ℝ} [Fact (0 < T)]

@[simp, grind =] theorem norm_trigCosine (N : ℕ) : ‖trigCosine T N‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ zero_le_one]; intro u
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    change ‖trigCosine T N (x : AddCircle T)‖ ≤ 1
    rw [trigCosine_coe, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  · have h0 := (trigCosine T N).norm_coe_le_norm (0 : AddCircle T)
    rwa [← AddCircle.coe_zero, trigCosine_coe, mul_zero, zero_div, Real.cos_zero,
      Complex.ofReal_one, norm_one] at h0

/-- Best uniform trigonometric approximation error of degree `N` for `f : C(AddCircle T, ℂ)`. -/
def bestTrigError (N : ℕ) (f : C(AddCircle T, ℂ)) : ℝ :=
  Metric.infDist f (trigPolySubspace T N : Set C(AddCircle T, ℂ))

/-- Definitional equation for `AddCircle.bestTrigError`. -/
theorem bestTrigError_def (N : ℕ) (f : C(AddCircle T, ℂ)) :
    bestTrigError N f = Metric.infDist f (trigPolySubspace T N : Set C(AddCircle T, ℂ)) := by rfl

@[simp, grind =] theorem bestTrigError_zero_fun (N : ℕ) :
    bestTrigError N (0 : C(AddCircle T, ℂ)) = 0 :=
  Metric.infDist_zero_of_mem (trigPolySubspace T N).zero_mem

/-- Every `f ∈ trigPolySubspace T N` has zero best trigonometric approximation error. -/
theorem bestTrigError_eq_zero_of_mem {N : ℕ} {f : C(AddCircle T, ℂ)}
    (hf : f ∈ trigPolySubspace T N) : bestTrigError N f = 0 := Metric.infDist_zero_of_mem hf

/-- Nonnegativity `0 ≤ bestTrigError N f`. -/
theorem bestTrigError_nonneg (N : ℕ) (f : C(AddCircle T, ℂ)) : 0 ≤ bestTrigError N f := by
  rw [bestTrigError_def]; exact Metric.infDist_nonneg

/-- Any `P ∈ trigPolySubspace T N` bounds `bestTrigError N f` by `‖f - P‖`. -/
theorem bestTrigError_le_norm_sub {N : ℕ} (f : C(AddCircle T, ℂ))
    {P : C(AddCircle T, ℂ)} (hP : P ∈ trigPolySubspace T N) : bestTrigError N f ≤ ‖f - P‖ := by
  simpa only [bestTrigError_def, dist_eq_norm] using Metric.infDist_le_dist_of_mem hP

/-- Trivial upper bound `bestTrigError N f ≤ ‖f‖`. -/
theorem bestTrigError_le_norm (N : ℕ) (f : C(AddCircle T, ℂ)) : bestTrigError N f ≤ ‖f‖ := by
  simpa using bestTrigError_le_norm_sub f (trigPolySubspace T N).zero_mem

/-- `bestTrigError N f` is antitone in the degree `N`. -/
theorem bestTrigError_antitone (f : C(AddCircle T, ℂ)) :
    Antitone (fun N : ℕ ↦ bestTrigError N f) := fun _ _ hN ↦ by
  simp only [bestTrigError_def]
  exact Metric.infDist_le_infDist_of_subset (trigPolySubspace_mono hN) ⟨0, Submodule.zero_mem _⟩

/-- The **Jackson singular integral operator** `(I_m f)(x) = (J_m^T * f)(x)`. -/
def circleJacksonMean (m : ℕ) (f : C(AddCircle T, ℂ)) : C(AddCircle T, ℂ) :=
  ⟨circleConv (circleJacksonKernel m) f,
    continuous_circleConv_left (continuous_circleJacksonKernel m)
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

/-- Definitional equation for `AddCircle.circleJacksonMean`. -/
theorem circleJacksonMean_def (m : ℕ) (f : C(AddCircle T, ℂ)) : circleJacksonMean m f =
    ⟨circleConv (circleJacksonKernel m) f,
      continuous_circleConv_left (continuous_circleJacksonKernel m)
        (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩ := by rfl

@[simp, grind =] theorem coe_circleJacksonMean (m : ℕ) (f : C(AddCircle T, ℂ)) :
    ⇑(circleJacksonMean m f) = circleConv (circleJacksonKernel m) f := by rfl

/-- Pointwise convolution formula for `AddCircle.circleJacksonMean`. -/
@[grind =] theorem circleJacksonMean_apply (m : ℕ) (f : C(AddCircle T, ℂ)) (x : AddCircle T) :
    circleJacksonMean m f x =
      ∫ y : AddCircle T, circleJacksonKernel m y • f (x - y) ∂haarAddCircle := by
  change circleConv (circleJacksonKernel m) f x = _; rw [circleConv_apply]

@[simp, grind =] theorem circleJacksonMean_zero_left (f : C(AddCircle T, ℂ)) :
    circleJacksonMean 0 f = 0 := by
  ext x; change circleConv (circleJacksonKernel 0) f x = 0
  rw [show circleJacksonKernel (T := T) 0 = 0 from funext circleJacksonKernel_zero_left,
    circleConv_zero_left]; rfl

@[simp, grind =] theorem circleJacksonMean_zero_right (m : ℕ) :
    circleJacksonMean m (0 : C(AddCircle T, ℂ)) = 0 := by
  ext x; change circleConv (circleJacksonKernel m) (0 : C(AddCircle T, ℂ)) x = 0
  rw [FunLike.coe_zero, circleConv_zero_right]; rfl

@[simp, grind =] theorem circleJacksonMean_one_left (f : C(AddCircle T, ℂ)) (x : AddCircle T) :
    circleJacksonMean 1 f x = fourierCoeff f 0 := by
  change circleConv (circleJacksonKernel 1) f x = fourierCoeff f 0
  rw [show circleJacksonKernel (T := T) 1 = fourier 0 by ext y; simp,
    circleConv_fourier_left, fourier_zero, one_smul]

private lemma fourierCoeff_sum_Icc {N : ℕ} (c : Finset.Icc (-(N : ℤ)) N → ℂ)
    (k : Finset.Icc (-(N : ℤ)) N) :
    fourierCoeff (⇑(∑ j : Finset.Icc (-(N : ℤ)) N, c j • fourier (T := T) j.val) : AddCircle T → ℂ)
      k.val = c k := by
  have hcont (j : Finset.Icc (-(N : ℤ)) N) :
      Integrable (fun x : AddCircle T ↦ c j * fourier (T := T) j.val x) haarAddCircle :=
    (continuous_const.mul (fourier j.val).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [show (⇑(∑ j : Finset.Icc (-(N : ℤ)) N, c j • fourier (T := T) j.val) : AddCircle T → ℂ) =
      ∑ j ∈ Finset.univ, fun x : AddCircle T ↦ c j * fourier (T := T) j.val x by
        ext x; simp [smul_eq_mul],
    congr_fun (fourierCoeff_sum Finset.univ _ fun j _ ↦ hcont j) k.val, Finset.sum_apply]
  simp_rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
  rw [Finset.sum_eq_single k
    (fun j _ hkj ↦ by simp [show k.val ≠ j.val from Subtype.coe_ne_coe.mpr hkj.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]; simp

/-- **Linear independence of `{fourier k : -N ≤ k ≤ N}`** in `C(AddCircle T, ℂ)`. -/
theorem linearIndependent_fourier_Icc (N : ℕ) :
    LinearIndependent ℂ (fun k : Finset.Icc (-(N : ℤ)) N ↦ fourier (T := T) k.val) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  rw [← fourierCoeff_sum_Icc (T := T) c j, hc]; simp [fourierCoeff]

/-- Canonical `ℂ`-basis of `trigPolySubspace T N` indexed by `Finset.Icc (-(N : ℤ)) N`. -/
def trigPolyBasis (N : ℕ) : Module.Basis (Finset.Icc (-(N : ℤ)) N) ℂ (trigPolySubspace T N) :=
  (Module.Basis.span (linearIndependent_fourier_Icc (T := T) N)).map
    (LinearEquiv.ofEq _ _ (by rw [trigPolySubspace_def]; congr 1; ext f; simp))

/-- Definitional equation for `AddCircle.trigPolyBasis`. -/
theorem trigPolyBasis_def (N : ℕ) : trigPolyBasis (T := T) N =
    (Module.Basis.span (linearIndependent_fourier_Icc (T := T) N)).map
      (LinearEquiv.ofEq _ _ (by rw [trigPolySubspace_def]; congr 1; ext f; simp)) := by rfl

@[simp, grind =] theorem coe_trigPolyBasis (N : ℕ) (k : Finset.Icc (-(N : ℤ)) N) :
    (trigPolyBasis (T := T) N k : C(AddCircle T, ℂ)) = fourier (T := T) k.val := by
  simp [trigPolyBasis, Module.Basis.span_apply]

@[simp, grind =] theorem trigPolyBasis_repr_apply (N : ℕ) (P : trigPolySubspace T N)
    (k : Finset.Icc (-(N : ℤ)) N) :
    (trigPolyBasis (T := T) N).repr P k = fourierCoeff (P : C(AddCircle T, ℂ)) k.val := by
  have hsum : (P : C(AddCircle T, ℂ)) = ∑ j : Finset.Icc (-(N : ℤ)) N,
      (trigPolyBasis (T := T) N).repr P j • fourier (T := T) j.val :=
    (congrArg Subtype.val ((trigPolyBasis (T := T) N).sum_repr P).symm).trans (by simp)
  rw [hsum, fourierCoeff_sum_Icc]

/-- Canonical `ℂ`-linear equivalence `trigPolySubspace T N ≃ₗ[ℂ] (Fin (2 * N + 1) → ℂ)`. -/
def trigPolyEquivFin (N : ℕ) : trigPolySubspace T N ≃ₗ[ℂ] (Fin (2 * N + 1) → ℂ) :=
  ((trigPolyBasis (T := T) N).reindex (finEquivIcc N).symm).equivFun

/-- Definitional equation for `AddCircle.trigPolyEquivFin`. -/
theorem trigPolyEquivFin_def (N : ℕ) : trigPolyEquivFin (T := T) N =
    ((trigPolyBasis (T := T) N).reindex (finEquivIcc N).symm).equivFun := by rfl

@[simp, grind =] theorem trigPolyEquivFin_apply (N : ℕ) (P : trigPolySubspace T N)
    (i : Fin (2 * N + 1)) : trigPolyEquivFin (T := T) N P i =
      fourierCoeff (P : C(AddCircle T, ℂ)) ((i.val : ℤ) - N) := by
  simp [trigPolyEquivFin_def, Module.Basis.equivFun_apply]

@[simp, grind =] theorem coe_trigPolyEquivFin_symm (N : ℕ) (c : Fin (2 * N + 1) → ℂ) :
    ((trigPolyEquivFin (T := T) N).symm c : C(AddCircle T, ℂ)) =
      ∑ i : Fin (2 * N + 1), c i • fourier (T := T) ((i.val : ℤ) - N) := by
  simp [trigPolyEquivFin_def, Module.Basis.equivFun_symm_apply]

/-- Finite-dimensionality of `trigPolySubspace T N` over `ℂ`. -/
instance instFiniteDimensionalTrigPolySubspace (N : ℕ) :
    FiniteDimensional ℂ (trigPolySubspace T N) := Module.Finite.of_basis (trigPolyBasis (T := T) N)

/-- Complex dimension `Module.finrank ℂ (trigPolySubspace T N) = 2 * N + 1`. -/
theorem finrank_trigPolySubspace (N : ℕ) :
    Module.finrank ℂ (trigPolySubspace T N) = 2 * N + 1 := by
  simpa using (trigPolyEquivFin (T := T) N).finrank_eq

/-- `trigPolySubspace T N` is proximinal in `C(AddCircle T, ℂ)`. -/
theorem isProximinal_trigPolySubspace (N : ℕ) :
    NormedSpace.IsProximinal (trigPolySubspace T N : Set C(AddCircle T, ℂ)) :=
  Submodule.isProximinal_of_finiteDimensional (trigPolySubspace T N)

/-- **Existence of best uniform trigonometric approximants** in `trigPolySubspace T N`. -/
theorem exists_mem_trigPolySubspace_norm_sub_eq (N : ℕ) (f : C(AddCircle T, ℂ)) :
    ∃ P ∈ trigPolySubspace T N, ‖f - P‖ = bestTrigError N f := by
  obtain ⟨P, hP⟩ := isProximinal_trigPolySubspace N f
  rw [NormedSpace.mem_metricProjSet_iff, dist_eq_norm, ← bestTrigError_def] at hP
  exact ⟨P, hP.1, hP.2⟩

/-- Translation invariance of `bestTrigError N` along `trigPolySubspace T N`. -/
theorem bestTrigError_sub_eq_of_mem {N : ℕ} (f : C(AddCircle T, ℂ))
    {P : C(AddCircle T, ℂ)} (hP : P ∈ trigPolySubspace T N) :
    bestTrigError N (f - P) = bestTrigError N f := by
  obtain ⟨Q, hQ, hQd⟩ := exists_mem_trigPolySubspace_norm_sub_eq N f
  obtain ⟨R, hR, hRd⟩ := exists_mem_trigPolySubspace_norm_sub_eq N (f - P)
  exact le_antisymm ((bestTrigError_le_norm_sub (f - P) (Submodule.sub_mem _ hQ hP)).trans
      (by rw [sub_sub_sub_cancel_right, hQd]))
    ((bestTrigError_le_norm_sub f (Submodule.add_mem _ hR hP)).trans
      (by rw [sub_add_eq_sub_sub, sub_right_comm, hRd]))

/-- Subadditivity of `bestTrigError N` in the approximated function. -/
theorem bestTrigError_add_le (N : ℕ) (f g : C(AddCircle T, ℂ)) :
    bestTrigError N (f + g) ≤ bestTrigError N f + bestTrigError N g := by
  obtain ⟨P, hP, hPd⟩ := exists_mem_trigPolySubspace_norm_sub_eq N f
  obtain ⟨Q, hQ, hQd⟩ := exists_mem_trigPolySubspace_norm_sub_eq N g
  refine (bestTrigError_le_norm_sub (f + g) (Submodule.add_mem _ hP hQ)).trans ?_
  rw [show f + g - (P + Q) = (f - P) + (g - Q) by abel, ← hPd, ← hQd]; exact norm_add_le _ _

end TrigPolyNormed

end AddCircle
