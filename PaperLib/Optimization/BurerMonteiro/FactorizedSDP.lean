module

public import PaperLib.Optimization.Conic.SymmetricKronecker
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Primal-Dual Semidefinite Programs and Barvinok–Pataki Rank Bounds

Equality-constrained semidefinite programs, Lagrangian weak duality, non-convex low-rank
Burer–Monteiro factorizations $X = Y Y^\top$, and the Barvinok–Pataki extreme-point rank theorem:

- Primal linear map `Optimization.sdpLinearMap`, formal adjoint `Optimization.sdpAdjoint`,
  feasible sets `Optimization.sdpFeasible` and `Optimization.dualSDPFeasible`, and weak duality
  `Optimization.dual_le_primal_sdpObj`.
- Rank-restricted feasible set `Optimization.bmManifold` and objective `Optimization.bmObj`.
- Barvinok–Pataki extreme-point rank bound `Optimization.extremePoint_rank_triangle_le`
  ($r(r + 1) / 2 \le m$) and exact global equivalence
  `Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge` when $m \le p(p + 1) / 2$.

## Main declarations

- `Optimization.sdpLinearMap`, `Optimization.sdpAdjoint`, `Optimization.sdpFeasible`,
  `Optimization.sdpObj`, `Optimization.dualSDPFeasible`, `Optimization.dual_le_primal_sdpObj`.
- `Optimization.bmManifold`, `Optimization.bmObj`,
  `Optimization.isCompact_bmManifold_of_isCompact_sdpFeasible`.
- `Optimization.exists_extremePoint_isMinOn_sdpObj`,
  `Optimization.extremePoint_rank_triangle_le`,
  `Optimization.exists_bm_global_min_eq_sdp_of_triangle_ge`.
-/

@[expose] public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Optimization

section FrobeniusHelpers

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma frobenius_real_inner_smul_left (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left r A B

private lemma frobenius_real_inner_smul_right (r : ℝ) (A B : Matrix m n ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, frobenius_real_inner_smul_left, real_inner_comm]

end FrobeniusHelpers

section SdpPrimal

variable {ι κ : Type*} [Fintype ι]

/-- Linear equality-constraint operator $\mathcal{A}(X)_k = \mathrm{tr}(A_k X)$ mapping an
$\iota \times \iota$ real matrix $X$ to $\mathbb{R}^\kappa$. -/
def sdpLinearMap (A : κ → Matrix ι ι ℝ) (X : Matrix ι ι ℝ) : κ → ℝ :=
  fun k ↦ (A k * X).trace

theorem sdpLinearMap_def (A : κ → Matrix ι ι ℝ) (X : Matrix ι ι ℝ) :
    sdpLinearMap A X = fun k ↦ (A k * X).trace := rfl

@[simp, grind =]
theorem sdpLinearMap_apply (A : κ → Matrix ι ι ℝ) (X : Matrix ι ι ℝ) (k : κ) :
    sdpLinearMap A X k = (A k * X).trace := rfl

@[simp]
theorem sdpLinearMap_zero (A : κ → Matrix ι ι ℝ) :
    sdpLinearMap A 0 = 0 := by
  ext k; simp

/-- Additivity of `sdpLinearMap A`. -/
theorem sdpLinearMap_add (A : κ → Matrix ι ι ℝ) (X₁ X₂ : Matrix ι ι ℝ) :
    sdpLinearMap A (X₁ + X₂) = sdpLinearMap A X₁ + sdpLinearMap A X₂ := by
  ext k; simp [Matrix.mul_add, trace_add]

/-- Subtraction preservation for `sdpLinearMap A`. -/
theorem sdpLinearMap_sub (A : κ → Matrix ι ι ℝ) (X₁ X₂ : Matrix ι ι ℝ) :
    sdpLinearMap A (X₁ - X₂) = sdpLinearMap A X₁ - sdpLinearMap A X₂ := by
  ext k; simp [Matrix.mul_sub, trace_sub]

/-- Real scalar homogeneity of `sdpLinearMap A`. -/
theorem sdpLinearMap_smul (A : κ → Matrix ι ι ℝ) (c : ℝ) (X : Matrix ι ι ℝ) :
    sdpLinearMap A (c • X) = c • sdpLinearMap A X := by
  ext k; simp [Matrix.mul_smul, trace_smul]

/-- For symmetric constraint matrices $A_k$, $\mathcal{A}(X^\top) = \mathcal{A}(X)$. -/
theorem sdpLinearMap_transpose {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (X : Matrix ι ι ℝ) :
    sdpLinearMap A Xᵀ = sdpLinearMap A X := by
  ext k
  simp only [sdpLinearMap_apply]
  calc (A k * Xᵀ).trace
      = ((A k * Xᵀ)ᵀ).trace := (trace_transpose _).symm
    _ = (X * (A k)ᵀ).trace := by rw [transpose_mul, transpose_transpose]
    _ = (X * A k).trace := by rw [(hA k).eq]
    _ = (A k * X).trace := trace_mul_comm X (A k)

/-- Primal semidefinite feasible set $\mathcal{C} = \{X \succeq 0 : \mathcal{A}(X) = b\}$. -/
def sdpFeasible (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) : Set (Matrix ι ι ℝ) :=
  {X : Matrix ι ι ℝ | X.PosSemidef ∧ sdpLinearMap A X = b}

theorem sdpFeasible_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) :
    sdpFeasible A b = {X : Matrix ι ι ℝ | X.PosSemidef ∧ sdpLinearMap A X = b} := rfl

@[simp, grind =]
theorem mem_sdpFeasible_iff {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {X : Matrix ι ι ℝ} :
    X ∈ sdpFeasible A b ↔ X.PosSemidef ∧ sdpLinearMap A X = b := Iff.rfl

/-- Convexity of the primal semidefinite feasible set `sdpFeasible A b`. -/
theorem convex_sdpFeasible (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) :
    Convex ℝ (sdpFeasible A b) := by
  intro X₁ hX₁ X₂ hX₂ α β hα hβ hsum
  refine ⟨(hX₁.1.smul hα).add (hX₂.1.smul hβ), ?_⟩
  rw [sdpLinearMap_add, sdpLinearMap_smul, sdpLinearMap_smul, hX₁.2, hX₂.2, ← add_smul, hsum,
    one_smul]

/-- Primal linear objective $\langle C, X \rangle = \mathrm{tr}(C^\top X)$. -/
def sdpObj (C X : Matrix ι ι ℝ) : ℝ :=
  (Cᵀ * X).trace

theorem sdpObj_def (C X : Matrix ι ι ℝ) :
    sdpObj C X = (Cᵀ * X).trace := rfl

/-- For symmetric cost matrix $C$, `sdpObj C X = (C * X).trace`. -/
theorem sdpObj_of_isSymm {C : Matrix ι ι ℝ} (hC : C.IsSymm) (X : Matrix ι ι ℝ) :
    sdpObj C X = (C * X).trace := by
  rw [sdpObj_def, hC.eq]

/-- **Extreme-point attainment for compact SDPs**: on any nonempty compact `sdpFeasible A b`,
the linear objective `sdpObj C` attains its minimum at an extreme point of `sdpFeasible A b`. -/
theorem exists_extremePoint_isMinOn_sdpObj {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    (C : Matrix ι ι ℝ) (hcomp : IsCompact (sdpFeasible A b))
    (hne : (sdpFeasible A b).Nonempty) :
    ∃ Xstar ∈ (sdpFeasible A b).extremePoints ℝ,
      IsMinOn (sdpObj C) (sdpFeasible A b) Xstar := by
  have hcont_obj : Continuous (sdpObj C) :=
    Continuous.matrix_trace (continuous_const.matrix_mul continuous_id)
  obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := hcomp.exists_isMinOn hne hcont_obj.continuousOn
  let optFace : Set (Matrix ι ι ℝ) :=
    sdpFeasible A b ∩ {X : Matrix ι ι ℝ | sdpObj C X = sdpObj C X₀}
  have hface_comp : IsCompact optFace :=
    hcomp.inter_right (isClosed_eq hcont_obj continuous_const)
  have hface_ne : optFace.Nonempty := ⟨X₀, hX₀_mem, rfl⟩
  obtain ⟨Xstar, ⟨hXs_feas, hXs_val⟩, hXs_max_norm⟩ :=
    hface_comp.exists_isMaxOn hface_ne (continuous_norm.pow 2).continuousOn
  have hXs_eq : sdpObj C Xstar = sdpObj C X₀ := hXs_val
  have hXs_min : IsMinOn (sdpObj C) (sdpFeasible A b) Xstar := fun X hX ↦ by
    change sdpObj C Xstar ≤ sdpObj C X
    rw [hXs_eq]
    exact hX₀_min hX
  refine ⟨Xstar, ⟨hXs_feas, fun X₁ hX₁ X₂ hX₂ hseg ↦ ?_⟩, hXs_min⟩
  obtain ⟨α, β, hα, hβ, hsum, hcomb⟩ := hseg
  have hlin : sdpObj C Xstar = α * sdpObj C X₁ + β * sdpObj C X₂ := by
    rw [← hcomb, sdpObj_def, sdpObj_def, sdpObj_def, Matrix.mul_add, trace_add,
      Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  have hge₁ : sdpObj C X₀ ≤ sdpObj C X₁ := hX₀_min hX₁
  have hge₂ : sdpObj C X₀ ≤ sdpObj C X₂ := hX₀_min hX₂
  have hsum_val : α * sdpObj C X₀ + β * sdpObj C X₀ = sdpObj C X₀ := by
    rw [← add_mul, hsum, one_mul]
  have hval₁ : sdpObj C X₁ = sdpObj C X₀ := by
    by_contra hne₁
    have hlt₁ : sdpObj C X₀ < sdpObj C X₁ := lt_of_le_of_ne hge₁ (Ne.symm hne₁)
    have h1 := mul_lt_mul_of_pos_left hlt₁ hα
    have h2 := mul_le_mul_of_nonneg_left hge₂ hβ.le
    linarith [hXs_eq]
  have hval₂ : sdpObj C X₂ = sdpObj C X₀ := by
    rw [hval₁] at hlin
    have hβ_eq : β * sdpObj C X₂ = β * sdpObj C X₀ := by linarith [hXs_eq]
    exact mul_left_cancel₀ hβ.ne' hβ_eq
  have hle₁ : ‖X₁‖ ^ 2 ≤ ‖Xstar‖ ^ 2 := hXs_max_norm ⟨hX₁, hval₁⟩
  have hle₂ : ‖X₂‖ ^ 2 ≤ ‖Xstar‖ ^ 2 := hXs_max_norm ⟨hX₂, hval₂⟩
  have hdiff_zero : ‖X₁ - X₂‖ ^ 2 = 0 := by
    have hid : ‖α • X₁ + β • X₂‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 =
        α * ‖X₁‖ ^ 2 + β * ‖X₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, frobenius_real_inner_smul_left,
        frobenius_real_inner_smul_right]
      have hβ_sub : β = 1 - α := by linarith
      rw [hβ_sub]
      ring
    have hle_comb : ‖Xstar‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 ≤ ‖Xstar‖ ^ 2 := by
      calc ‖Xstar‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2
          = ‖α • X₁ + β • X₂‖ ^ 2 + α * β * ‖X₁ - X₂‖ ^ 2 := by rw [hcomb]
        _ = α * ‖X₁‖ ^ 2 + β * ‖X₂‖ ^ 2 := hid
        _ ≤ α * ‖Xstar‖ ^ 2 + β * ‖Xstar‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ hα.le) (mul_le_mul_of_nonneg_left hle₂ hβ.le)
        _ = ‖Xstar‖ ^ 2 := by rw [← add_mul, hsum, one_mul]
    have hprod_pos : 0 < α * β := mul_pos hα hβ
    have hnn : 0 ≤ ‖X₁ - X₂‖ ^ 2 := sq_nonneg _
    nlinarith
  have hX₁₂ : X₁ = X₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))
  subst hX₁₂
  rw [← hcomb, ← add_smul, hsum, one_smul]

end SdpPrimal

section SdpAdjoint

variable {ι κ : Type*} [Fintype κ]

/-- Formal adjoint operator $\mathcal{A}^*(\mu) = \sum_{k \in \kappa} \mu_k A_k$. -/
def sdpAdjoint (A : κ → Matrix ι ι ℝ) (μ : κ → ℝ) : Matrix ι ι ℝ :=
  ∑ k : κ, μ k • A k

theorem sdpAdjoint_def (A : κ → Matrix ι ι ℝ) (μ : κ → ℝ) :
    sdpAdjoint A μ = ∑ k : κ, μ k • A k := rfl

@[simp]
theorem sdpAdjoint_zero (A : κ → Matrix ι ι ℝ) :
    sdpAdjoint A 0 = 0 := by
  simp [sdpAdjoint_def]

/-- Additivity of `sdpAdjoint A`. -/
theorem sdpAdjoint_add (A : κ → Matrix ι ι ℝ) (μ₁ μ₂ : κ → ℝ) :
    sdpAdjoint A (μ₁ + μ₂) = sdpAdjoint A μ₁ + sdpAdjoint A μ₂ := by
  simp [sdpAdjoint_def, add_smul, Finset.sum_add_distrib]

/-- Subtraction preservation for `sdpAdjoint A`. -/
theorem sdpAdjoint_sub (A : κ → Matrix ι ι ℝ) (μ₁ μ₂ : κ → ℝ) :
    sdpAdjoint A (μ₁ - μ₂) = sdpAdjoint A μ₁ - sdpAdjoint A μ₂ := by
  simp [sdpAdjoint_def, sub_smul, Finset.sum_sub_distrib]

/-- Real scalar homogeneity of `sdpAdjoint A`. -/
theorem sdpAdjoint_smul (A : κ → Matrix ι ι ℝ) (c : ℝ) (μ : κ → ℝ) :
    sdpAdjoint A (c • μ) = c • sdpAdjoint A μ := by
  simp [sdpAdjoint_def, mul_smul, Finset.smul_sum]

/-- Symmetry of $\mathcal{A}^*(\mu)$ when every constraint matrix $A_k$ is symmetric. -/
theorem isSymm_sdpAdjoint {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm) (μ : κ → ℝ) :
    (sdpAdjoint A μ).IsSymm := by
  rw [Matrix.IsSymm, sdpAdjoint_def, transpose_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [transpose_smul, (hA k).eq]

/-- Dual semidefinite feasible set
$\{\mu \in \mathbb{R}^\kappa : (C - \mathcal{A}^*(\mu)) \succeq 0\}$. -/
def dualSDPFeasible (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) : Set (κ → ℝ) :=
  {μ : κ → ℝ | (C - sdpAdjoint A μ).PosSemidef}

theorem dualSDPFeasible_def (A : κ → Matrix ι ι ℝ) (C : Matrix ι ι ℝ) :
    dualSDPFeasible A C = {μ : κ → ℝ | (C - sdpAdjoint A μ).PosSemidef} := rfl

@[simp, grind =]
theorem mem_dualSDPFeasible_iff {A : κ → Matrix ι ι ℝ} {C : Matrix ι ι ℝ} {μ : κ → ℝ} :
    μ ∈ dualSDPFeasible A C ↔ (C - sdpAdjoint A μ).PosSemidef := Iff.rfl

end SdpAdjoint

section AdjointAndDuality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Adjointness identity $\langle \mathcal{A}^*(\mu), X \rangle_F = \mu \cdot \mathcal{A}(X)$ for
symmetric $A_k$. -/
theorem frobenius_inner_sdpAdjoint_left {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (μ : κ → ℝ) (X : Matrix ι ι ℝ) :
    ⟪sdpAdjoint A μ, X⟫_ℝ = μ ⬝ᵥ sdpLinearMap A X := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    (isSymm_sdpAdjoint hA μ).eq, sdpAdjoint_def, Finset.sum_mul, trace_sum]
  simp [dotProduct, Matrix.smul_mul]

/-- Trace adjointness $\mathrm{tr}(\mathcal{A}^*(\mu) X) = \mu \cdot \mathcal{A}(X)$. -/
theorem trace_sdpAdjoint_mul (A : κ → Matrix ι ι ℝ) (μ : κ → ℝ) (X : Matrix ι ι ℝ) :
    (sdpAdjoint A μ * X).trace = μ ⬝ᵥ sdpLinearMap A X := by
  rw [sdpAdjoint_def, Finset.sum_mul, trace_sum]
  simp [dotProduct, Matrix.smul_mul]

/-- **Primal-dual weak duality**: for any symmetric $C$, primal feasible
$X \in \mathrm{sdpFeasible}\;A\;b$,
and dual feasible $\mu \in \mathrm{dualSDPFeasible}\;A\;C$,
$b \cdot \mu \le \mathrm{sdpObj}\;C\;X$ with exact duality gap
$\mathrm{sdpObj}\;C\;X - b \cdot \mu = \mathrm{tr}((C - \mathcal{A}^*(\mu)) X)$. -/
theorem dual_le_primal_sdpObj {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hC : C.IsSymm) {X : Matrix ι ι ℝ} (hX : X ∈ sdpFeasible A b)
    {μ : κ → ℝ} (hμ : μ ∈ dualSDPFeasible A C) :
    b ⬝ᵥ μ ≤ sdpObj C X ∧ sdpObj C X - b ⬝ᵥ μ = ((C - sdpAdjoint A μ) * X).trace := by
  have hnn : 0 ≤ ((C - sdpAdjoint A μ) * X).trace := hμ.trace_mul_nonneg hX.1
  have hident : ((C - sdpAdjoint A μ) * X).trace = sdpObj C X - b ⬝ᵥ μ := by
    rw [Matrix.sub_mul, trace_sub, ← sdpObj_of_isSymm hC, trace_sdpAdjoint_mul, hX.2,
      dotProduct_comm]
  exact ⟨by linarith, hident.symm⟩

end AdjointAndDuality

section BMManifold

variable {ι κ : Type*} [Fintype ι]

/-- Rank-restricted Burer–Monteiro search space
$\mathcal{M}_p = \{Y \in \mathbb{R}^{\iota \times \tau} : \mathcal{A}(Y Y^\top) = b\}$. -/
def bmManifold (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] :
    Set (Matrix ι τ ℝ) :=
  {Y : Matrix ι τ ℝ | sdpLinearMap A (Y * Yᵀ) = b}

theorem bmManifold_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] :
    bmManifold A b τ = {Y : Matrix ι τ ℝ | sdpLinearMap A (Y * Yᵀ) = b} := rfl

variable {τ : Type*} [Fintype τ]

@[simp, grind =]
theorem mem_bmManifold_iff {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {Y : Matrix ι τ ℝ} :
    Y ∈ bmManifold A b τ ↔ sdpLinearMap A (Y * Yᵀ) = b := Iff.rfl

/-- Burer–Monteiro quadratic objective $f(Y) = \langle C Y, Y \rangle = \mathrm{tr}(Y^\top C Y)$. -/
def bmObj (C : Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) : ℝ :=
  (Yᵀ * (C * Y)).trace

theorem bmObj_def (C : Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    bmObj C Y = (Yᵀ * (C * Y)).trace := rfl

/-- Exact cost identity $f(Y) = \mathrm{sdpObj}\;C\;(Y Y^\top)$ for symmetric $C$. -/
theorem bmObj_eq_sdpObj_mul_transpose {C : Matrix ι ι ℝ} (hC : C.IsSymm) (Y : Matrix ι τ ℝ) :
    bmObj C Y = sdpObj C (Y * Yᵀ) := by
  rw [bmObj_def, sdpObj_of_isSymm hC, trace_mul_comm Yᵀ (C * Y), Matrix.mul_assoc]

/-- Every Burer–Monteiro feasible matrix $Y \in \mathrm{bmManifold}\;A\;b\;\tau$ maps via
$X = Y Y^\top$ into `sdpFeasible A b` with $\|Y\|_F^2 = \mathrm{tr}(Y Y^\top)$ and
$\mathrm{rank}(Y Y^\top) = \mathrm{rank}(Y) \le |\tau|$. -/
theorem mul_transpose_mem_sdpFeasible {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {Y : Matrix ι τ ℝ}
    (hY : Y ∈ bmManifold A b τ) :
    Y * Yᵀ ∈ sdpFeasible A b ∧
      ‖Y‖ ^ 2 = (Y * Yᵀ).trace ∧
      (Y * Yᵀ).rank = Y.rank ∧
      Y.rank ≤ Fintype.card τ := by
  have hpsd : (Y * Yᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Y
  refine ⟨⟨hpsd, hY⟩, ?_, rank_self_mul_transpose Y, rank_le_card_width Y⟩
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, trace_mul_comm]

/-- If `sdpFeasible A b` is compact, then `bmManifold A b τ` is compact for every finite `τ`. -/
theorem isCompact_bmManifold_of_isCompact_sdpFeasible {A : κ → Matrix ι ι ℝ} {b : κ → ℝ}
    (hcomp : IsCompact (sdpFeasible A b)) :
    IsCompact (bmManifold A b τ) := by
  have hclosed : IsClosed (bmManifold A b τ) := by
    have hcont : Continuous (fun Y : Matrix ι τ ℝ ↦ sdpLinearMap A (Y * Yᵀ)) :=
      continuous_pi fun k ↦ Continuous.matrix_trace <|
        continuous_const.matrix_mul (continuous_id.matrix_mul continuous_id.matrix_transpose)
    exact isClosed_eq hcont continuous_const
  rcases (bmManifold A b τ).eq_empty_or_nonempty with hemp | ⟨Y₀, hY₀⟩
  · rw [hemp]; exact isCompact_empty
  · have htr_bdd : BddAbove (Matrix.trace '' sdpFeasible A b) :=
      (hcomp.image (Continuous.matrix_trace continuous_id)).bddAbove
    obtain ⟨R, hR⟩ := htr_bdd
    refine Metric.isCompact_of_isClosed_isBounded hclosed
      (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt R, fun Y hY ↦ ?_⟩)
    have hsq : ‖Y‖ ^ 2 ≤ R := by
      rw [(mul_transpose_mem_sdpFeasible hY).2.1]
      exact hR ⟨Y * Yᵀ, (mul_transpose_mem_sdpFeasible hY).1, rfl⟩
    exact Real.le_sqrt_of_sq_le hsq

end BMManifold

section BarvinokPataki

private lemma posSemidef_spectral_factorization {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) ℝ),
      r = X.rank ∧
      U * Uᵀ = X ∧
      (∀ Δ : Matrix (Fin r) (Fin r) ℝ, U * Δ * Uᵀ = 0 → Δ = 0) := by
  classical
  let _inst : Fintype ι := Fintype.ofFinite ι
  have hH : X.IsHermitian := hX.isHermitian
  let V : Matrix ι ι ℝ := ↑hH.eigenvectorUnitary
  have hV_mem : V ∈ Matrix.orthogonalGroup ι ℝ := hH.eigenvectorUnitary.prop
  have hVT_V : Vᵀ * V = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff']
  have hV_VT : V * Vᵀ = 1 := by rwa [← Matrix.mem_orthogonalGroup_iff]
  let ev : ι → ℝ := hH.eigenvalues
  have hspec : X = V * diagonal ev * Vᵀ := by
    have h := hH.spectral_theorem
    simpa only [V, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.mul_assoc] using h
  have hev_nn : ∀ i : ι, 0 ≤ ev i := fun i ↦ hX.eigenvalues_nonneg i
  let P := {i : ι // 0 < ev i}
  have hr_eq : X.rank = Fintype.card P := by
    have hunitV : IsUnit V.det := by
      have hd := congr_arg Matrix.det hV_VT
      rw [det_mul, det_transpose, det_one] at hd
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hd; exact zero_ne_one hd
    have hunitVT : IsUnit Vᵀ.det := by rw [det_transpose]; exact hunitV
    have hrank_diag : X.rank = (diagonal ev).rank := by
      rw [hspec, rank_mul_eq_left_of_isUnit_det Vᵀ _ hunitVT,
        rank_mul_eq_right_of_isUnit_det V _ hunitV]
    rw [hrank_diag, rank_diagonal]
    exact Fintype.card_congr ⟨fun ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_ne (hev_nn i) hi.symm⟩,
      fun ⟨i, hi⟩ ↦ ⟨i, hi.ne'⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let U : Matrix ι (Fin (Fintype.card P)) ℝ := Matrix.of fun i q ↦
    V i (eP.symm q).val * Real.sqrt (ev (eP.symm q).val)
  have hU_UT : U * Uᵀ = X := by
    have hVd : V * diagonal ev = Matrix.of fun i x ↦ V i x * ev x := by
      ext i x; simp [mul_diagonal]
    rw [hspec, hVd]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply]
    have hsumP : (∑ q : Fin (Fintype.card P),
          V i (eP.symm q).val * Real.sqrt (ev (eP.symm q).val) *
            (V j (eP.symm q).val * Real.sqrt (ev (eP.symm q).val))) =
        ∑ p : P, V i p.val * ev p.val * V j p.val := by
      rw [← eP.sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      have hsq : Real.sqrt (ev p.val) * Real.sqrt (ev p.val) = ev p.val :=
        Real.mul_self_sqrt (hev_nn p.val)
      calc V i p.val * Real.sqrt (ev p.val) * (V j p.val * Real.sqrt (ev p.val))
          = V i p.val * (Real.sqrt (ev p.val) * Real.sqrt (ev p.val)) * V j p.val := by ring
        _ = V i p.val * ev p.val * V j p.val := by rw [hsq]
    rw [hsumP]
    have hsub : (∑ p : P, V i p.val * ev p.val * V j p.val) =
        ∑ x ∈ Finset.univ with 0 < ev x, V i x * ev x * V j x :=
      (Finset.sum_subtype {x : ι | 0 < ev x} (fun _ ↦ by simp)
        (fun x ↦ V i x * ev x * V j x)).symm
    rw [hsub]
    symm
    calc (∑ x : ι, V i x * ev x * V j x)
        = (∑ x ∈ Finset.univ with 0 < ev x, V i x * ev x * V j x) +
            ∑ x ∈ Finset.univ with ¬ 0 < ev x, V i x * ev x * V j x :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 < ev x) _).symm
      _ = ∑ x ∈ Finset.univ with 0 < ev x, V i x * ev x * V j x := by
          have hz : (∑ x ∈ Finset.univ with ¬ 0 < ev x, V i x * ev x * V j x) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
              have hev0 : ev x = 0 := le_antisymm hx (hev_nn x)
              simp [hev0]
          rw [hz, add_zero]
  have hUT_U : Uᵀ * U = diagonal (fun q : Fin (Fintype.card P) ↦ ev (eP.symm q).val) := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, transpose_apply, U, of_apply, diagonal_apply]
    have hsum : (∑ i : ι, V i (eP.symm q₁).val * Real.sqrt (ev (eP.symm q₁).val) *
        (V i (eP.symm q₂).val * Real.sqrt (ev (eP.symm q₂).val))) =
        Real.sqrt (ev (eP.symm q₁).val) * Real.sqrt (ev (eP.symm q₂).val) *
          (Vᵀ * V) (eP.symm q₁).val (eP.symm q₂).val := by
      simp only [Matrix.mul_apply, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 := congr_fun (congr_fun hVT_V (eP.symm q₁).val) (eP.symm q₂).val
    rw [hsum, h1, Matrix.one_apply]
    by_cases hq : q₁ = q₂
    · subst hq; simp [Real.mul_self_sqrt (hev_nn _)]
    · have hne : (eP.symm q₁).val ≠ (eP.symm q₂).val := fun hval ↦
        hq (eP.symm.injective (Subtype.ext hval))
      simp [hq, hne]
  refine ⟨Fintype.card P, U, hr_eq.symm, hU_UT, fun Δ hΔ ↦ ?_⟩
  let Dinv : Matrix (Fin (Fintype.card P)) (Fin (Fintype.card P)) ℝ :=
    diagonal (fun q ↦ (ev (eP.symm q).val)⁻¹)
  have hleft : Dinv * (Uᵀ * U) = 1 := by
    rw [hUT_U, diagonal_mul_diagonal]
    ext q₁ q₂
    rw [diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (eP.symm q₁).property.ne'
    · rfl
  have hright : (Uᵀ * U) * Dinv = 1 := by
    rw [hUT_U, diagonal_mul_diagonal]
    ext q₁ q₂
    rw [diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (eP.symm q₁).property.ne'
    · rfl
  have h0 : (Dinv * Uᵀ) * (U * Δ * Uᵀ) * (U * Dinv) = 0 := by rw [hΔ]; simp
  calc Δ = 1 * Δ * 1 := by simp
    _ = (Dinv * (Uᵀ * U)) * Δ * ((Uᵀ * U) * Dinv) := by rw [hleft, hright]
    _ = (Dinv * Uᵀ) * (U * Δ * Uᵀ) * (U * Dinv) := by simp only [Matrix.mul_assoc]
    _ = 0 := h0

private lemma one_add_smul_posSemidef_of_norm_lt {r : ℕ} {Δ : Matrix (Fin r) (Fin r) ℝ}
    {ε : ℝ} (hΔ : Δ.IsSymm) (hε_nn : 0 ≤ ε) (hε_lt : ε * ‖Δ‖ ≤ 1) :
    (1 + ε • Δ).PosSemidef := by
  have hH : (1 + ε • Δ).IsHermitian := by
    rw [isHermitian_iff_isSymm]; exact isSymm_one.add (hΔ.smul ε)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x ↦ ?_
  simp only [star_trivial, add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have hcs : |x ⬝ᵥ (Δ *ᵥ x)| ≤ ‖Δ‖ * (x ⬝ᵥ x) := by
    have hinner : x ⬝ᵥ (Δ *ᵥ x) = ⟪Δ, vecMulVec x x⟫_ℝ := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, mul_left_comm]
    have hvec_norm : ‖vecMulVec x x‖ = x ⬝ᵥ x := by
      have hsq : ‖vecMulVec x x‖ ^ 2 = (x ⬝ᵥ x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [vecMulVec_apply, dotProduct]
        calc (∑ i : Fin r, ∑ j : Fin r, x i * x j * (x i * x j))
            = ∑ i : Fin r, ∑ j : Fin r, (x i * x i) * (x j * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin r, x i * x i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
      nlinarith [norm_nonneg (vecMulVec x x)]
    rw [hinner]
    exact (abs_real_inner_le_norm Δ (vecMulVec x x)).trans_eq (by rw [hvec_norm])
  have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have h1 : -(‖Δ‖ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (Δ *ᵥ x) := (abs_le.mp hcs).1
  have h2 : -(ε * ‖Δ‖ * (x ⬝ᵥ x)) ≤ ε * (x ⬝ᵥ (Δ *ᵥ x)) := by
    have hm := mul_le_mul_of_nonneg_left h1 hε_nn
    linarith
  have h3 : ε * ‖Δ‖ * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hε_lt hx_nn
  linarith

/-- **Barvinok–Pataki extreme-point rank bound**: every extreme point $X$ of `sdpFeasible A b`
has rank $r = \mathrm{rank}(X)$ satisfying $r (r + 1) / 2 \le |\kappa|$. -/
theorem extremePoint_rank_triangle_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {X : Matrix ι ι ℝ}
    (hX : X ∈ (sdpFeasible A b).extremePoints ℝ) :
    X.rank * (X.rank + 1) / 2 ≤ Fintype.card κ := by
  by_contra hgt
  push Not at hgt
  obtain ⟨r, U, hr_eq, hU_UT, hU_inj⟩ := posSemidef_spectral_factorization hX.1.1
  rw [← hr_eq, ← card_upperTriIdx r] at hgt
  let L : (UpperTriIdx r → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun v := sdpLinearMap A (U * svecInv v * Uᵀ)
      map_add' v₁ v₂ := by
        rw [svecInv_add, Matrix.mul_add, Matrix.add_mul, sdpLinearMap_add]
      map_smul' c v := by
        have hsv : svecInv (c • v) = c • svecInv v :=
          (SymmFrobenius.toMatrix.comp
            (SymmFrobenius.svecLinearEquiv r).symm.toLinearMap).map_smul c v
        simp only [RingHom.id_apply, hsv, Matrix.mul_smul, Matrix.smul_mul, sdpLinearMap_smul] }
  have hnot_inj : ¬ Function.Injective L := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
  let Δ : Matrix (Fin r) (Fin r) ℝ := svecInv v
  have hΔ_symm : Δ.IsSymm := isSymm_svecInv v
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hv_ne <| by
    have hs := congr_arg Matrix.svec h0
    rwa [svec_zero, show Δ.svec = v from
      (SymmFrobenius.svecLinearEquiv r).apply_symm_apply v] at hs
  let ε : ℝ := 1 / (‖Δ‖ + 1)
  have hε_pos : 0 < ε := div_pos zero_lt_one (by linarith [norm_nonneg Δ])
  have hε_lt : ε * ‖Δ‖ ≤ 1 := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_one (by linarith [norm_nonneg Δ])]; linarith
  have hε_lt_neg : ε * ‖-Δ‖ ≤ 1 := by rwa [norm_neg]
  let X₁ : Matrix ι ι ℝ := U * (1 + ε • Δ) * Uᵀ
  let X₂ : Matrix ι ι ℝ := U * (1 - ε • Δ) * Uᵀ
  have hX₁_psd : X₁.PosSemidef := by
    simpa only [X₁, conjTranspose_eq_transpose_of_trivial] using
      (one_add_smul_posSemidef_of_norm_lt hΔ_symm hε_pos.le hε_lt).mul_mul_conjTranspose_same U
  have hX₂_psd : X₂.PosSemidef := by
    have heq : (1 : Matrix (Fin r) (Fin r) ℝ) - ε • Δ = 1 + ε • (-Δ) := by
      rw [smul_neg, sub_eq_add_neg]
    simpa only [X₂, heq, conjTranspose_eq_transpose_of_trivial] using
      PosSemidef.mul_mul_conjTranspose_same
        (one_add_smul_posSemidef_of_norm_lt hΔ_symm.neg hε_pos.le hε_lt_neg) U
  have hL0 : sdpLinearMap A (U * Δ * Uᵀ) = 0 := hv_ker
  have hX₁_mem : X₁ ∈ sdpFeasible A b := by
    refine ⟨hX₁_psd, ?_⟩
    have hsplit : X₁ = X + ε • (U * Δ * Uᵀ) := by
      dsimp [X₁]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_UT,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit, sdpLinearMap_add, sdpLinearMap_smul, hL0, smul_zero, add_zero, hX.1.2]
  have hX₂_mem : X₂ ∈ sdpFeasible A b := by
    refine ⟨hX₂_psd, ?_⟩
    have hsplit : X₂ = X - ε • (U * Δ * Uᵀ) := by
      dsimp [X₂]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_UT,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hsplit, sdpLinearMap_sub, sdpLinearMap_smul, hL0, smul_zero, sub_zero, hX.1.2]
  have hseg : X ∈ openSegment ℝ X₁ X₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    simp only [X₁, X₂, ← hU_UT, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hX₁_eq : X₁ = X := hX.2 hX₁_mem hX₂_mem hseg
  have hUDU_zero : U * Δ * Uᵀ = 0 := by
    have hdiff : X₁ - X = ε • (U * Δ * Uᵀ) := by
      dsimp [X₁]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU_UT,
        Matrix.mul_smul, Matrix.smul_mul, add_sub_cancel_left]
    rw [hX₁_eq, sub_self] at hdiff
    exact (smul_eq_zero.mp hdiff.symm).resolve_left hε_pos.ne'
  exact hΔ_ne (hU_inj Δ hUDU_zero)

private lemma triangle_lt_succ (p : ℕ) :
    p * (p + 1) / 2 < (p + 1) * (p + 2) / 2 := by
  obtain ⟨k, hk0⟩ := Nat.even_mul_succ_self p
  have hk : p * (p + 1) = 2 * k := by omega
  have h2 : (p + 1) * (p + 2) = 2 * (k + (p + 1)) := by
    calc (p + 1) * (p + 2) = p * (p + 1) + 2 * (p + 1) := by ring
      _ = 2 * k + 2 * (p + 1) := by rw [hk]
      _ = 2 * (k + (p + 1)) := by ring
  rw [hk, h2, Nat.mul_div_right _ (by positivity), Nat.mul_div_right _ (by positivity)]
  omega

/-- **Exact Burer–Monteiro global relaxation equivalence**: if `sdpFeasible A b` is compact and
nonempty, $C$ is symmetric, and $|\kappa| \le |\tau|(|\tau| + 1) / 2$, then `bmManifold A b τ` is
compact and nonempty, and there exists $Y^\star \in \mathrm{bmManifold}\;A\;b\;\tau$ such that
$Y^\star (Y^\star)^\top$ is an optimal extreme point of `sdpFeasible A b` and $Y^\star$ globally
minimizes `bmObj C` over `bmManifold A b τ` with `bmObj C Ystar = sdpObj C (Ystar * Ystarᵀ)`. -/
theorem exists_bm_global_min_eq_sdp_of_triangle_ge {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hC : C.IsSymm) (hcomp : IsCompact (sdpFeasible A b))
    (hne : (sdpFeasible A b).Nonempty)
    (hp : Fintype.card κ ≤ Fintype.card τ * (Fintype.card τ + 1) / 2) :
    IsCompact (bmManifold A b τ) ∧
      ∃ Ystar ∈ bmManifold A b τ,
        Ystar * Ystarᵀ ∈ (sdpFeasible A b).extremePoints ℝ ∧
        IsMinOn (sdpObj C) (sdpFeasible A b) (Ystar * Ystarᵀ) ∧
        IsMinOn (bmObj C) (bmManifold A b τ) Ystar ∧
        bmObj C Ystar = sdpObj C (Ystar * Ystarᵀ) := by
  obtain ⟨Xstar, hXs_ext, hXs_min⟩ := exists_extremePoint_isMinOn_sdpObj C hcomp hne
  have htri : Xstar.rank * (Xstar.rank + 1) / 2 ≤ Fintype.card τ * (Fintype.card τ + 1) / 2 :=
    (extremePoint_rank_triangle_le hXs_ext).trans hp
  have hr_le_p : Xstar.rank ≤ Fintype.card τ := by
    by_contra hlt
    push Not at hlt
    have hmul : (Fintype.card τ + 1) * (Fintype.card τ + 2) ≤ Xstar.rank * (Xstar.rank + 1) :=
      Nat.mul_le_mul hlt (by omega)
    have hdiv : (Fintype.card τ + 1) * (Fintype.card τ + 2) / 2 ≤
        Xstar.rank * (Xstar.rank + 1) / 2 := Nat.div_le_div_right hmul
    exact absurd (htri.trans_lt (triangle_lt_succ (Fintype.card τ))) (not_lt_of_ge hdiv)
  obtain ⟨r, U, hr_eq, hU_UT, _⟩ := posSemidef_spectral_factorization hXs_ext.1.1
  rw [← hr_eq] at hr_le_p
  let eτ : Fin (Fintype.card τ) ≃ τ := (Fintype.equivFin τ).symm
  let emb : Fin r → τ := fun q ↦ eτ ⟨q.val, q.isLt.trans_le hr_le_p⟩
  have hemb_inj : Function.Injective emb := fun q₁ q₂ h ↦ by
    have h1 := eτ.injective h
    exact Fin.ext (Fin.mk.inj h1)
  classical
  let Ystar : Matrix ι τ ℝ := Matrix.of fun i t ↦
    ∑ q : Fin r, if emb q = t then U i q else 0
  have hYs_YT : Ystar * Ystarᵀ = Xstar := by
    rw [← hU_UT]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, Ystar, of_apply]
    have hterm : ∀ q : Fin r,
        (∑ t : τ, (if emb q = t then U i q else 0) *
          ∑ q' : Fin r, if emb q' = t then U j q' else 0) = U i q * U j q := fun q ↦ by
      rw [Finset.sum_eq_single (emb q)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single q]
        · simp
        · intro q' _ hq'
          have hne_emb : emb q' ≠ emb q := fun h ↦ hq' (hemb_inj h)
          simp [hne_emb]
        · intro habs; exact False.elim (habs (Finset.mem_univ q))
      · intro t _ ht; simp [ht.symm]
      · intro habs; exact False.elim (habs (Finset.mem_univ (emb q)))
    calc (∑ t : τ, (∑ q : Fin r, if emb q = t then U i q else 0) *
            ∑ q' : Fin r, if emb q' = t then U j q' else 0)
        = ∑ q : Fin r, ∑ t : τ, (if emb q = t then U i q else 0) *
            ∑ q' : Fin r, if emb q' = t then U j q' else 0 := by
          simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ q : Fin r, U i q * U j q := Finset.sum_congr rfl fun q _ ↦ hterm q
  have hYs_mem : Ystar ∈ bmManifold A b τ := by
    rw [mem_bmManifold_iff, hYs_YT]; exact hXs_ext.1.2
  refine ⟨isCompact_bmManifold_of_isCompact_sdpFeasible hcomp, Ystar, hYs_mem, ?_, ?_, ?_,
    bmObj_eq_sdpObj_mul_transpose hC Ystar⟩
  · rwa [hYs_YT]
  · rwa [hYs_YT]
  · intro Y hY
    change bmObj C Ystar ≤ bmObj C Y
    rw [bmObj_eq_sdpObj_mul_transpose hC Ystar, bmObj_eq_sdpObj_mul_transpose hC Y, hYs_YT]
    exact hXs_min (mul_transpose_mem_sdpFeasible hY).1

/-- **Tightness of the Barvinok–Pataki rank bound on `Fin 2`**: for $m = 3$ constraints fixing
all entries of $X = I_2$ on `Fin 2`, $I_2$ is the unique feasible point (hence an extreme point)
of rank $r = 2$ achieving $r(r+1)/2 = 3 = m$, while `bmManifold` at $p = 1$ (`Fin 1`) is empty;
moreover, for $m = 1$ trace constraint $\mathrm{tr}(X) = 1$, both feasible ($I_2 / 2$) and
infeasible ($2 I_2$) symmetric PSD matrices exist on `Fin 2`. -/
theorem exists_tight_extremePoint_rank_fin2 :
    (∃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 3 → ℝ),
      (∀ k, (A k).IsSymm) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ (sdpFeasible A b).extremePoints ℝ ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 ∧
      bmManifold A b (Fin 1) = ∅) ∧
    (∃ (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℝ),
      X₁ ∈ sdpFeasible (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1) ∧
      X₂ ∉ sdpFeasible (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 1)) := by
  refine ⟨?_, ?_⟩
  · let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of ![![1, 0], ![0, 0]],
        Matrix.of ![![0, 0], ![0, 1]],
        Matrix.of ![![0, 1], ![1, 0]]]
    let b : Fin 3 → ℝ := ![1, 1, 0]
    have hA_symm : ∀ k, (A k).IsSymm := fun k ↦ by
      fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [A])
    have heq_singleton : sdpFeasible A b = {(1 : Matrix (Fin 2) (Fin 2) ℝ)} := by
      ext X
      simp only [mem_sdpFeasible_iff, mem_singleton_iff]
      refine ⟨fun ⟨hpsd, hlin⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hsymm : X.IsSymm := isHermitian_iff_isSymm.mp hpsd.isHermitian
        have h0 : (Matrix.of ![![1, 0], ![0, 0]] * X).trace = 1 := congr_fun hlin 0
        have h1 : (Matrix.of ![![0, 0], ![0, 1]] * X).trace = 1 := congr_fun hlin 1
        have h2 : (Matrix.of ![![0, 1], ![1, 0]] * X).trace = 0 := congr_fun hlin 2
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, of_apply,
          cons_val_zero, cons_val_one, Fin.isValue] at h0 h1 h2
        have h01_eq : X 1 0 = X 0 1 := congr_fun (congr_fun hsymm 0) 1
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
      · subst h
        refine ⟨PosSemidef.one, ?_⟩
        ext k; fin_cases k <;>
          simp [sdpLinearMap_apply, A, b, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    have hrank_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      rw [rank_one, Fintype.card_fin]
    refine ⟨A, b, hA_symm, ?_, hrank_one, ?_⟩
    · rw [heq_singleton, extremePoints_singleton]; exact mem_singleton _
    · rw [Set.eq_empty_iff_forall_notMem]
      intro Y hY
      have hfeas := (mul_transpose_mem_sdpFeasible hY).1
      have hrank := (mul_transpose_mem_sdpFeasible hY).2.2.1
      have hle := (mul_transpose_mem_sdpFeasible hY).2.2.2
      rw [heq_singleton, mem_singleton_iff] at hfeas
      rw [hfeas, hrank_one] at hrank
      simp only [Fintype.card_fin] at hle
      omega
  · refine ⟨(1 / 2 : ℝ) • 1, (2 : ℝ) • 1, ?_, ?_⟩
    · refine ⟨PosSemidef.one.smul (by norm_num), ?_⟩
      ext k; fin_cases k
      simp [sdpLinearMap_apply, Matrix.trace, Matrix.diag_apply]
    · intro h
      have h0 := congr_fun h.2 0
      simp [sdpLinearMap_apply, Matrix.trace, Matrix.diag_apply] at h0
      norm_num at h0

end BarvinokPataki

end Optimization
