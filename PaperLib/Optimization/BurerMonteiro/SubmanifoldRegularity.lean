module

public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Constraint Regularity, Tangent Spaces, and Normal Retraction on Burer–Monteiro Manifolds

Linear-independence constraint qualification, Gram matrix positive definiteness, orthogonal tangent
and normal spaces, quantitative Banach contraction normal retraction, and equality of geometric
curve and linearized tangent spaces for smooth Burer–Monteiro manifolds:

- `Optimization.IsRegularBMPoint`, `Optimization.IsRegularBMManifold`, `Optimization.bmGramMatrix`,
  and `Optimization.isRegularBMPoint_iff_posDef_bmGramMatrix`.
- `Optimization.bmLinearizedTangent`, `Optimization.bmCurveTangent`, `Optimization.bmNormalMap`,
  `Optimization.bmNormalSpace`, and `Optimization.finrank_bmLinearizedTangent_add_card`.
- `Optimization.exists_bmNormalRetraction` and `Optimization.bmCurveTangent_eq_bmLinearizedTangent`.

## Main declarations

- `Optimization.IsRegularBMPoint`, `Optimization.IsRegularBMManifold`,
  `Optimization.bmGramMatrix`, `Optimization.isRegularBMPoint_iff_posDef_bmGramMatrix`.
- `Optimization.bmLinearizedTangent`, `Optimization.bmCurveTangent`, `Optimization.bmNormalMap`,
  `Optimization.bmNormalSpace`, `Optimization.finrank_bmLinearizedTangent_add_card`.
- `Optimization.exists_bmNormalRetraction`, `Optimization.bmCurveTangent_eq_bmLinearizedTangent`.
-/

@[expose] public section

open Matrix Set Filter Topology Metric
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

section MatrixDerivHelper

/-- Entrywise characterization of `HasDerivAt` for matrix-valued curves
$\gamma : \mathbb{R} \to \mathrm{Matrix}\;\iota\;\tau\;\mathbb{R}$. -/
theorem hasDerivAt_matrix_iff {ι τ : Type*} [Finite ι] [Finite τ]
    {γ : ℝ → Matrix ι τ ℝ} {V : Matrix ι τ ℝ} {t₀ : ℝ} :
    HasDerivAt γ V t₀ ↔ ∀ (i : ι) (r : τ), HasDerivAt (fun t ↦ γ t i r) (V i r) t₀ := by
  cases nonempty_fintype ι
  cases nonempty_fintype τ
  refine ⟨fun h i r ↦ ?_, fun h ↦ ?_⟩
  · have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (γ (t₀ + t) - γ t₀)) (𝓝[≠] 0)
        (𝓝 ((ContinuousLinearMap.toSpanSingleton ℝ V) 1)) := by
      refine (h.hasFDerivAt.hasFDerivWithinAt (s := Set.univ)).lim
        (tendsto_id.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ ↦ trivial) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (inv_mul_cancel₀ ht).symm
    have h1 : (ContinuousLinearMap.toSpanSingleton ℝ V) 1 = V := by simp
    rw [h1] at hlim
    have helem : Continuous (fun M : Matrix ι τ ℝ ↦ M i r) := continuous_id.matrix_elem i r
    exact hasDerivAt_iff_tendsto_slope_zero.mpr (helem.tendsto V |>.comp hlim)
  · let φ : ℝ → (ι → τ → ℝ) := fun t i r ↦ γ t i r
    let φ' : ι → τ → ℝ := fun i r ↦ V i r
    have hφ : HasDerivAt φ φ' t₀ :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun r ↦ h i r
    let toMat : (ι → τ → ℝ) →L[ℝ] Matrix ι τ ℝ :=
      { toFun := Matrix.of
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        cont := continuous_id.matrixOf }
    have hcomp := (toMat.hasFDerivAt.comp t₀ hφ.hasFDerivAt).hasDerivAt
    have hfn : ⇑toMat ∘ φ = γ := rfl
    have hval : (toMat ∘SL ContinuousLinearMap.toSpanSingleton ℝ φ') 1 = V := by
      ext i r; simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl
    rwa [hfn, hval] at hcomp

end MatrixDerivHelper

section RegularityPoint

variable {ι κ τ : Type*} [Fintype ι]

/-- Linear-independence constraint qualification at $Y \in \mathbb{R}^{\iota \times \tau}$:
the constraint gradients $\{A_k Y\}_{k \in \kappa}$ are linearly independent over $\mathbb{R}$. -/
def IsRegularBMPoint (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) : Prop :=
  LinearIndependent ℝ (fun k : κ ↦ A k * Y)

theorem isRegularBMPoint_def (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    IsRegularBMPoint A Y = LinearIndependent ℝ (fun k : κ ↦ A k * Y) := rfl

@[simp, grind =]
theorem isRegularBMPoint_iff {A : κ → Matrix ι ι ℝ} {Y : Matrix ι τ ℝ} :
    IsRegularBMPoint A Y ↔ LinearIndependent ℝ (fun k : κ ↦ A k * Y) := Iff.rfl

end RegularityPoint

section RegularityManifoldAndLinearized

variable {ι κ : Type*} [Fintype ι]

/-- Global regularity of the Burer–Monteiro search space `bmManifold A b τ`: every feasible
$Y \in \mathrm{bmManifold}\;A\;b\;\tau$ satisfies `IsRegularBMPoint A Y`. -/
def IsRegularBMManifold (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] : Prop :=
  ∀ Y ∈ bmManifold A b τ, IsRegularBMPoint A Y

theorem isRegularBMManifold_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (τ : Type*) [Fintype τ] :
    IsRegularBMManifold A b τ = ∀ Y ∈ bmManifold A b τ, IsRegularBMPoint A Y := rfl

variable {τ : Type*} [Fintype τ]

@[simp, grind =]
theorem isRegularBMManifold_iff {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} :
    IsRegularBMManifold A b τ ↔ ∀ Y ∈ bmManifold A b τ, IsRegularBMPoint A Y := Iff.rfl

/-- Constraint Gram matrix $G(Y)_{ij} = \langle A_i Y, A_j Y \rangle_{\mathbb{R}}$. -/
noncomputable def bmGramMatrix (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ⟪A i * Y, A j * Y⟫_ℝ

theorem bmGramMatrix_def (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    bmGramMatrix A Y = Matrix.of fun i j ↦ ⟪A i * Y, A j * Y⟫_ℝ := rfl

@[simp, grind =]
theorem bmGramMatrix_apply (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) (i j : κ) :
    bmGramMatrix A Y i j = ⟪A i * Y, A j * Y⟫_ℝ := rfl

/-- Symmetry of the constraint Gram matrix `bmGramMatrix A Y`. -/
theorem isSymm_bmGramMatrix (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    (bmGramMatrix A Y).IsSymm := by
  ext i j
  rw [transpose_apply, bmGramMatrix_apply, bmGramMatrix_apply, real_inner_comm]

/-- **Gram positive-definiteness criterion**: for finite constraint index `κ`,
`IsRegularBMPoint A Y` holds if and only if `bmGramMatrix A Y` is positive definite. -/
theorem isRegularBMPoint_iff_posDef_bmGramMatrix [Finite κ]
    (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    IsRegularBMPoint A Y ↔ (bmGramMatrix A Y).PosDef := by
  cases nonempty_fintype κ
  have hH : (bmGramMatrix A Y).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_bmGramMatrix A Y)
  have hquad : ∀ w : κ → ℝ, w ⬝ᵥ (bmGramMatrix A Y *ᵥ w) = ‖∑ k : κ, w k • (A k * Y)‖ ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [sum_inner, frobenius_real_inner_smul_left, frobenius_real_inner_smul_right,
      dotProduct, mulVec, bmGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (A i * Y) (A j * Y)]; ring
  rw [isRegularBMPoint_iff, Fintype.linearIndependent_iff]
  refine ⟨fun hli ↦ PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ ?_,
    fun hpd w hsum k ↦ ?_⟩
  · rw [star_trivial, hquad w]
    have hne : ∑ k : κ, w k • (A k * Y) ≠ 0 := fun h0 ↦ hw (funext (hli w h0))
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · by_contra hwk
    have hw_ne : w ≠ 0 := fun h0 ↦ hwk (congr_fun h0 k)
    have hpos := hpd.dotProduct_mulVec_pos hw_ne
    rw [star_trivial, hquad w, hsum, norm_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Linearized constraint tangent space
$K_Y = \{\dot{Y} \in \mathbb{R}^{\iota \times \tau} :
\mathcal{A}(\dot{Y} Y^\top + Y \dot{Y}^\top) = 0\}$. -/
def bmLinearizedTangent (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    Submodule ℝ (Matrix ι τ ℝ) where
  carrier := {V : Matrix ι τ ℝ | sdpLinearMap A (V * Yᵀ + Y * Vᵀ) = 0}
  add_mem' {V₁ V₂} h₁ h₂ := by
    change sdpLinearMap A ((V₁ + V₂) * Yᵀ + Y * (V₁ + V₂)ᵀ) = 0
    have heq : (V₁ + V₂) * Yᵀ + Y * (V₁ + V₂)ᵀ =
        (V₁ * Yᵀ + Y * V₁ᵀ) + (V₂ * Yᵀ + Y * V₂ᵀ) := by
      rw [Matrix.add_mul, transpose_add, Matrix.mul_add]; abel
    rw [heq, sdpLinearMap_add, h₁, h₂, add_zero]
  zero_mem' := by simp
  smul_mem' c {V} hV := by
    change sdpLinearMap A ((c • V) * Yᵀ + Y * (c • V)ᵀ) = 0
    have heq : (c • V) * Yᵀ + Y * (c • V)ᵀ = c • (V * Yᵀ + Y * Vᵀ) := by
      rw [Matrix.smul_mul, transpose_smul, Matrix.mul_smul, smul_add]
    rw [heq, sdpLinearMap_smul, hV, smul_zero]

@[simp, grind =]
theorem mem_bmLinearizedTangent_iff {A : κ → Matrix ι ι ℝ} {Y V : Matrix ι τ ℝ} :
    V ∈ bmLinearizedTangent A Y ↔ sdpLinearMap A (V * Yᵀ + Y * Vᵀ) = 0 := Iff.rfl

/-- Geometric curve tangent set at $Y$: velocities $\gamma'(0)$ of differentiable curves
$\gamma : \mathbb{R} \to \mathbb{R}^{\iota \times \tau}$ with $\gamma(0) = Y$ that remain in
`bmManifold A b τ` near $0$. -/
def bmCurveTangent (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (Y : Matrix ι τ ℝ) :
    Set (Matrix ι τ ℝ) :=
  {V : Matrix ι τ ℝ | ∃ γ : ℝ → Matrix ι τ ℝ,
    γ 0 = Y ∧ (∀ᶠ t in 𝓝 0, γ t ∈ bmManifold A b τ) ∧ HasDerivAt γ V 0}

theorem bmCurveTangent_def (A : κ → Matrix ι ι ℝ) (b : κ → ℝ) (Y : Matrix ι τ ℝ) :
    bmCurveTangent A b Y = {V : Matrix ι τ ℝ | ∃ γ : ℝ → Matrix ι τ ℝ,
      γ 0 = Y ∧ (∀ᶠ t in 𝓝 0, γ t ∈ bmManifold A b τ) ∧ HasDerivAt γ V 0} := rfl

/-- Every curve velocity in `bmCurveTangent A b Y` lies in `bmLinearizedTangent A Y`. -/
theorem bmCurveTangent_subset_bmLinearizedTangent (A : κ → Matrix ι ι ℝ) (b : κ → ℝ)
    (Y : Matrix ι τ ℝ) :
    bmCurveTangent A b Y ⊆ (bmLinearizedTangent A Y : Set (Matrix ι τ ℝ)) := by
  rintro V ⟨γ, hγ0, hγ_mem, hγ_deriv⟩
  have hγ_entry := hasDerivAt_matrix_iff.mp hγ_deriv
  rw [SetLike.mem_coe, mem_bmLinearizedTangent_iff]
  ext k
  simp only [sdpLinearMap_apply, Pi.zero_apply]
  let g : ℝ → ℝ := fun t ↦ (A k * (γ t * (γ t)ᵀ)).trace
  have hg_const : g =ᶠ[𝓝 0] fun _ ↦ b k :=
    hγ_mem.mono fun t ht ↦ congr_fun ht k
  have hg_deriv_zero : HasDerivAt g 0 0 :=
    (hasDerivAt_const (0 : ℝ) (b k)).congr_of_eventuallyEq hg_const
  have hentry : ∀ i j : ι,
      HasDerivAt (fun t ↦ ∑ r : τ, γ t i r * γ t j r)
        (∑ r : τ, (V i r * Y j r + Y i r * V j r)) 0 := fun i j ↦ by
    refine HasDerivAt.fun_sum fun r _ ↦ ?_
    simpa [hγ0] using (hγ_entry i r).fun_mul (hγ_entry j r)
  have htrace : g = fun t ↦ ∑ i : ι, ∑ j : ι, A k i j * ∑ r : τ, γ t j r * γ t i r := by
    ext t; simp [g, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hd : HasDerivAt (fun t ↦ ∑ i : ι, ∑ j : ι, A k i j * ∑ r : τ, γ t j r * γ t i r)
      (∑ i : ι, ∑ j : ι, A k i j * ∑ r : τ, (V j r * Y i r + Y j r * V i r)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦
      HasDerivAt.fun_sum fun j _ ↦ (hentry j i).const_mul (A k i j)
  rw [← htrace] at hd
  have hval : (∑ i : ι, ∑ j : ι, A k i j * ∑ r : τ, (V j r * Y i r + Y j r * V i r)) =
      (A k * (V * Yᵀ + Y * Vᵀ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, transpose_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_add_distrib]
  rw [hval] at hd
  exact hd.unique hg_deriv_zero

end RegularityManifoldAndLinearized

section NormalSpace

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ]

/-- Normal-space linear combination $\mathcal{A}^*(w) Y = \sum_{k \in \kappa} w_k (A_k Y)$. -/
def bmNormalMap (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) : (κ → ℝ) →ₗ[ℝ] Matrix ι τ ℝ where
  toFun w := sdpAdjoint A w * Y
  map_add' w₁ w₂ := by rw [sdpAdjoint_add, Matrix.add_mul]
  map_smul' c w := by simp [sdpAdjoint_smul, Matrix.smul_mul]

theorem bmNormalMap_def (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) (w : κ → ℝ) :
    bmNormalMap A Y w = sdpAdjoint A w * Y := rfl

@[simp, grind =]
theorem bmNormalMap_apply (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) (w : κ → ℝ) :
    bmNormalMap A Y w = sdpAdjoint A w * Y := rfl

theorem bmNormalMap_eq_sum (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) (w : κ → ℝ) :
    bmNormalMap A Y w = ∑ k : κ, w k • (A k * Y) := by
  rw [bmNormalMap_apply, sdpAdjoint_def]
  ext i r
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Normal subspace $\mathrm{span}_{\mathbb{R}}\{A_k Y : k \in \kappa\} \subseteq
\mathbb{R}^{\iota \times \tau}$. -/
def bmNormalSpace (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) : Submodule ℝ (Matrix ι τ ℝ) :=
  LinearMap.range (bmNormalMap A Y)

theorem bmNormalSpace_def (A : κ → Matrix ι ι ℝ) (Y : Matrix ι τ ℝ) :
    bmNormalSpace A Y = LinearMap.range (bmNormalMap A Y) := rfl

end NormalSpace

section GramAndOrthogonal

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- Quadratic-form identity $w \cdot (G(Y) w) = \|\mathcal{A}^*(w) Y\|_F^2$ and linear-operator
identity $G(Y) w = \mathcal{A}(\mathcal{A}^*(w) Y Y^\top)$ for symmetric $A_k$. -/
theorem bmGramMatrix_quad_and_mulVec {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (Y : Matrix ι τ ℝ) (w : κ → ℝ) :
    w ⬝ᵥ (bmGramMatrix A Y *ᵥ w) = ‖bmNormalMap A Y w‖ ^ 2 ∧
      bmGramMatrix A Y *ᵥ w = sdpLinearMap A (sdpAdjoint A w * (Y * Yᵀ)) := by
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, bmNormalMap_eq_sum, inner_sum]
    simp only [sum_inner, frobenius_real_inner_smul_left, frobenius_real_inner_smul_right,
      dotProduct, mulVec, bmGramMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (A i * Y) (A j * Y)]; ring
  · ext i
    rw [sdpLinearMap_apply, sdpAdjoint_def, Finset.sum_mul, Matrix.mul_sum, trace_sum]
    simp only [mulVec, dotProduct, bmGramMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, (hA i).eq]
    calc (Yᵀ * A i * (A j * Y)).trace * w j
        = w j * ((A i * (A j * Y)) * Yᵀ).trace := by
          rw [mul_comm, Matrix.mul_assoc Yᵀ, trace_mul_comm Yᵀ]
      _ = w j * (A i * (A j * (Y * Yᵀ))).trace := by simp only [Matrix.mul_assoc]

/-- For symmetric constraint matrices $A_k$, `bmLinearizedTangent A Y` equals
$\{\dot{Y} : \mathcal{A}(\dot{Y} Y^\top) = 0\}$, $\{\dot{Y} : \forall k,
\langle A_k Y, \dot{Y} \rangle_{\mathbb{R}} = 0\}$, and the Frobenius orthogonal complement of
`bmNormalSpace A Y`. -/
theorem mem_bmLinearizedTangent_iff_normal_orth {A : κ → Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (Y V : Matrix ι τ ℝ) :
    (V ∈ bmLinearizedTangent A Y ↔ sdpLinearMap A (V * Yᵀ) = 0) ∧
      (V ∈ bmLinearizedTangent A Y ↔ ∀ k : κ, ⟪A k * Y, V⟫_ℝ = 0) ∧
      (V ∈ bmLinearizedTangent A Y ↔ ∀ U ∈ bmNormalSpace A Y, ⟪U, V⟫_ℝ = 0) := by
  have hsym : sdpLinearMap A (V * Yᵀ + Y * Vᵀ) = (2 : ℝ) • sdpLinearMap A (V * Yᵀ) := by
    have ht : (V * Yᵀ)ᵀ = Y * Vᵀ := by rw [transpose_mul, transpose_transpose]
    rw [sdpLinearMap_add, ← ht, sdpLinearMap_transpose hA, two_smul]
  have h1 : V ∈ bmLinearizedTangent A Y ↔ sdpLinearMap A (V * Yᵀ) = 0 := by
    rw [mem_bmLinearizedTangent_iff, hsym, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left two_ne_zero, fun h ↦ Or.inr h⟩
  have hpair : ∀ k : κ, (A k * (V * Yᵀ)).trace = ⟪A k * Y, V⟫_ℝ := fun k ↦ by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, (hA k).eq, Matrix.mul_assoc Yᵀ, trace_mul_comm Yᵀ, Matrix.mul_assoc]
  have h2 : V ∈ bmLinearizedTangent A Y ↔ ∀ k : κ, ⟪A k * Y, V⟫_ℝ = 0 := by
    rw [h1]
    exact ⟨fun h k ↦ by rw [← hpair k]; exact congr_fun h k,
      fun h ↦ funext fun k ↦ by rw [sdpLinearMap_apply, hpair k, h k, Pi.zero_apply]⟩
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  refine ⟨fun h U hU ↦ ?_, fun h k ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hU
    rw [bmNormalMap_eq_sum, sum_inner]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [frobenius_real_inner_smul_left, h k, mul_zero]
  · classical
    exact h (A k * Y) ⟨Pi.single k 1, by
      rw [bmNormalMap_eq_sum, Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro habs; exact False.elim (habs (Finset.mem_univ k))⟩

/-- **Tangent space dimension formula**: under `IsRegularBMPoint A Y` and symmetric $A_k$,
$\dim K_Y + |\kappa| = |\iota| \cdot |\tau|$. -/
theorem finrank_bmLinearizedTangent_add_card {A : κ → Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) {Y : Matrix ι τ ℝ} (hreg : IsRegularBMPoint A Y) :
    Module.finrank ℝ (bmLinearizedTangent A Y) + Fintype.card κ =
      Fintype.card ι * Fintype.card τ := by
  classical
  let L_tan : Matrix ι τ ℝ →ₗ[ℝ] (κ → ℝ) :=
    { toFun V := sdpLinearMap A (V * Yᵀ)
      map_add' V₁ V₂ := by rw [Matrix.add_mul, sdpLinearMap_add]
      map_smul' c V := by simp [Matrix.smul_mul, sdpLinearMap_smul] }
  have hker : LinearMap.ker L_tan = bmLinearizedTangent A Y := by
    ext V
    exact ((mem_bmLinearizedTangent_iff_normal_orth hA Y V).1).symm
  have hG_pd : (bmGramMatrix A Y).PosDef := (isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp hreg
  have hG_unit : IsUnit (bmGramMatrix A Y).det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  have hsurj : Function.Surjective L_tan := fun u ↦ by
    refine ⟨bmNormalMap A Y ((bmGramMatrix A Y)⁻¹ *ᵥ u), ?_⟩
    change sdpLinearMap A ((sdpAdjoint A ((bmGramMatrix A Y)⁻¹ *ᵥ u) * Y) * Yᵀ) = u
    rw [Matrix.mul_assoc, ← (bmGramMatrix_quad_and_mulVec hA Y _).2,
      mulVec_mulVec, mul_nonsing_inv _ hG_unit, one_mulVec]
  have hadd := L_tan.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, hker,
    Module.finrank_matrix, Module.finrank_self, mul_one] at hadd
  omega

private lemma sdpLinearMap_quad_norm_sub_le {A : κ → Matrix ι ι ℝ} (hA : ∀ k, (A k).IsSymm)
    (δ₁ δ₂ : Matrix ι τ ℝ) :
    ‖sdpLinearMap A (δ₁ * δ₁ᵀ) - sdpLinearMap A (δ₂ * δ₂ᵀ)‖ ≤
      ((∑ k : κ, ‖A k‖) + 1) * (‖δ₁‖ + ‖δ₂‖) * ‖δ₁ - δ₂‖ := by
  let M_A : ℝ := (∑ k : κ, ‖A k‖) + 1
  have hMA_pos : 0 < M_A := by
    dsimp [M_A]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k)]
  rw [← sdpLinearMap_sub, pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  have hdecomp : δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ = (δ₁ - δ₂) * δ₁ᵀ + δ₂ * (δ₁ - δ₂)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, transpose_apply,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have htr_le : |(A k * (δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ)).trace| ≤
      ‖A k‖ * ‖δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ‖ := by
    have hin : (A k * (δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ)).trace = ⟪A k, δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ⟫_ℝ := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, (hA k).eq]
    rw [hin]; exact abs_real_inner_le_norm _ _
  have hnorm_diff : ‖δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ‖ ≤ (‖δ₁‖ + ‖δ₂‖) * ‖δ₁ - δ₂‖ := by
    rw [hdecomp, ← frobenius_norm_transpose δ₁, ← frobenius_norm_transpose (δ₁ - δ₂)]
    calc ‖(δ₁ - δ₂) * δ₁ᵀ + δ₂ * (δ₁ - δ₂)ᵀ‖
        ≤ ‖(δ₁ - δ₂) * δ₁ᵀ‖ + ‖δ₂ * (δ₁ - δ₂)ᵀ‖ := norm_add_le _ _
      _ ≤ ‖δ₁ - δ₂‖ * ‖δ₁ᵀ‖ + ‖δ₂‖ * ‖(δ₁ - δ₂)ᵀ‖ :=
          add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
      _ = (‖δ₁ᵀ‖ + ‖δ₂‖) * ‖(δ₁ - δ₂)ᵀ‖ := by
          rw [frobenius_norm_transpose (δ₁ - δ₂)]; ring
  have hAk_le : ‖A k‖ ≤ M_A := by
    dsimp [M_A]
    linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (A j)) (Finset.mem_univ k)]
  calc |sdpLinearMap A (δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ) k|
      ≤ ‖A k‖ * ‖δ₁ * δ₁ᵀ - δ₂ * δ₂ᵀ‖ := htr_le
    _ ≤ M_A * ((‖δ₁‖ + ‖δ₂‖) * ‖δ₁ - δ₂‖) :=
        mul_le_mul hAk_le hnorm_diff (norm_nonneg _) hMA_pos.le
    _ = M_A * (‖δ₁‖ + ‖δ₂‖) * ‖δ₁ - δ₂‖ := by ring

private lemma mapsTo_bmNormalRetraction [DecidableEq κ] {A : κ → Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) {Y η : Matrix ι τ ℝ} {M_G M_N : ℝ}
    (hMG_pos : 0 < M_G) (hMN_pos : 0 < M_N)
    (hLN_le : ∀ v : κ → ℝ, ‖bmNormalMap A Y v‖ ≤ M_N * ‖v‖)
    (hLG_le : ∀ u : κ → ℝ, ‖(bmGramMatrix A Y)⁻¹ *ᵥ u‖ ≤ M_G * ‖u‖) :
    let M_A := (∑ k : κ, ‖A k‖) + 1
    let r_Y := 1 / (8 * M_G * M_A * M_N ^ 2)
    let C_Y := 2 * M_G * M_A
    let r_η := min r_Y (C_Y * ‖η‖ ^ 2)
    let T : (κ → ℝ) → (κ → ℝ) := fun w ↦
      -(1 / 2 : ℝ) •
        ((bmGramMatrix A Y)⁻¹ *ᵥ
          sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ))
    ‖η‖ ≤ M_N * r_Y → MapsTo T (closedBall 0 r_η) (closedBall 0 r_η) := by
  intro M_A r_Y C_Y r_η T hη_le_MNr w hw
  have hMA_pos : 0 < M_A := by
    dsimp [M_A]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k)]
  have hr_pos : 0 < r_Y := by positivity
  have hrη_nn : 0 ≤ r_η := le_min hr_pos.le (by positivity)
  have hrη_le_r : r_η ≤ r_Y := min_le_left _ _
  have hMNr_small : M_G * M_A * M_N ^ 2 * r_Y = 1 / 8 := by dsimp [r_Y]; field_simp
  rw [mem_closedBall_zero_iff] at hw ⊢
  have hδ_norm : ‖η + bmNormalMap A Y w‖ ≤ ‖η‖ + M_N * r_η :=
    (norm_add_le _ _).trans
      (add_le_add le_rfl ((hLN_le w).trans (mul_le_mul_of_nonneg_left hw hMN_pos.le)))
  have hq_norm : ‖sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ)‖ ≤
      M_A * (‖η‖ + M_N * r_η) ^ 2 := by
    have h0 := sdpLinearMap_quad_norm_sub_le hA (η + bmNormalMap A Y w) 0
    simp only [Matrix.zero_mul, sdpLinearMap_zero, sub_zero, norm_zero, add_zero] at h0
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hδ_norm 2
    have h0' : ‖sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ)‖ ≤
        M_A * ‖η + bmNormalMap A Y w‖ ^ 2 := by simpa [M_A, sq, mul_assoc] using h0
    exact h0'.trans (mul_le_mul_of_nonneg_left hsq hMA_pos.le)
  have hTw_le : ‖T w‖ ≤ (1 / 2) * M_G * M_A * (‖η‖ + M_N * r_η) ^ 2 := by
    change ‖-(1 / 2 : ℝ) • ((bmGramMatrix A Y)⁻¹ *ᵥ
      sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 := (hLG_le _).trans (mul_le_mul_of_nonneg_left hq_norm hMG_pos.le)
    linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine le_min ?_ ?_
  · have hsum_le : ‖η‖ + M_N * r_η ≤ 2 * M_N * r_Y := by
      linarith [mul_le_mul_of_nonneg_left hrη_le_r hMN_pos.le]
    have hsq_le : (‖η‖ + M_N * r_η) ^ 2 ≤ 4 * M_N ^ 2 * r_Y ^ 2 := by
      linarith [pow_le_pow_left₀ (by positivity) hsum_le 2,
        show (2 * M_N * r_Y) ^ 2 = 4 * M_N ^ 2 * r_Y ^ 2 by ring]
    have hm := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ (1 / 2) * M_G * M_A)
    have hsimp : (1 / 2) * M_G * M_A * (4 * M_N ^ 2 * r_Y ^ 2) =
        2 * (M_G * M_A * M_N ^ 2 * r_Y) * r_Y := by ring
    rw [hsimp, hMNr_small] at hm; linarith
  · rcases eq_or_lt_of_le (norm_nonneg η) with hη0 | hη_pos
    · have hr0 : r_η = 0 := le_antisymm ((min_le_right _ _).trans (by simp [← hη0])) hrη_nn
      simp [T, norm_le_zero_iff.mp (hw.trans_eq hr0), norm_eq_zero.mp hη0.symm]
    · have hMN_rη : M_N * r_η ≤ ‖η‖ := by
        have h1 : r_η ≤ C_Y * ‖η‖ ^ 2 := min_le_right _ _
        have hdir : M_N * (C_Y * ‖η‖) ≤ 2 * (M_G * M_A * M_N ^ 2 * r_Y) := by
          dsimp [C_Y]; linarith [mul_le_mul_of_nonneg_left hη_le_MNr
            (by positivity : 0 ≤ 2 * M_G * M_A * M_N)]
        rw [hMNr_small] at hdir
        have hCY_η : C_Y * ‖η‖ ≤ 1 / M_N := (le_div_iff₀ hMN_pos).mpr (by linarith)
        have hm1 := mul_le_mul_of_nonneg_left h1 hMN_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hCY_η (mul_nonneg hMN_pos.le (norm_nonneg η))
        have hcancel : (1 / M_N) * (M_N * ‖η‖) = ‖η‖ := by field_simp
        nlinarith
      have hsum2 : (‖η‖ + M_N * r_η) ^ 2 ≤ 4 * ‖η‖ ^ 2 := by
        linarith [pow_le_pow_left₀ (by positivity)
          (show ‖η‖ + M_N * r_η ≤ 2 * ‖η‖ by linarith) 2,
          show (2 * ‖η‖) ^ 2 = 4 * ‖η‖ ^ 2 by ring]
      have hm := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ (1 / 2) * M_G * M_A)
      dsimp [C_Y]; linarith

/-- **Quantitative normal-space retraction**: at any regular feasible point
$Y \in \mathrm{bmManifold}\;A\;b\;\tau$ (`IsRegularBMPoint A Y`) with symmetric $A_k$, there exist
radii $\Delta_Y > 0, r_Y > 0$ and a constant $C_Y \ge 0$ such that for every tangent vector
$\eta \in \mathrm{bmLinearizedTangent}\;A\;Y$ with $\|\eta\|_F \le \Delta_Y$, there exists
$w \in \mathbb{R}^\kappa$ satisfying:
1. $Y + \eta + \mathrm{bmNormalMap}\;A\;Y\;w \in \mathrm{bmManifold}\;A\;b\;\tau$, and
2. $\|w\|_\infty \le C_Y \|\eta\|_F^2$ and $\|w\|_\infty \le r_Y$. -/
theorem exists_bmNormalRetraction {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {Y : Matrix ι τ ℝ}
    (hA : ∀ k, (A k).IsSymm) (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y) :
    ∃ (Δ_Y r_Y C_Y : ℝ), 0 < Δ_Y ∧ 0 < r_Y ∧ 0 ≤ C_Y ∧
      ∀ η ∈ bmLinearizedTangent A Y, ‖η‖ ≤ Δ_Y →
        ∃ w : κ → ℝ,
          Y + η + bmNormalMap A Y w ∈ bmManifold A b τ ∧
          ‖w‖ ≤ r_Y ∧
          ‖w‖ ≤ C_Y * ‖η‖ ^ 2 := by
  classical
  let G := bmGramMatrix A Y
  have hG_pd : G.PosDef := (isRegularBMPoint_iff_posDef_bmGramMatrix A Y).mp hreg
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
  let M_G : ℝ := (∑ i : κ, ∑ j : κ, |G⁻¹ i j|) + 1
  let M_N : ℝ := (∑ k : κ, ‖A k * Y‖) + 1
  let M_A : ℝ := (∑ k : κ, ‖A k‖) + 1
  have hMG_pos : 0 < M_G := by
    dsimp [M_G]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (G⁻¹ i j)]
  have hMN_pos : 0 < M_N := by
    dsimp [M_N]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k * Y)]
  have hMA_pos : 0 < M_A := by
    dsimp [M_A]; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ norm_nonneg (A k)]
  have hLN_le : ∀ v : κ → ℝ, ‖bmNormalMap A Y v‖ ≤ M_N * ‖v‖ := fun v ↦ by
    rw [bmNormalMap_eq_sum]
    calc ‖∑ k : κ, v k • (A k * Y)‖
        ≤ ∑ k : κ, ‖v k • (A k * Y)‖ := norm_sum_le _ _
      _ ≤ ∑ k : κ, ‖v‖ * ‖A k * Y‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v k) (norm_nonneg _)
      _ = (∑ k : κ, ‖A k * Y‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ M_N * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [M_N]; linarith) (norm_nonneg v)
  have hLG_le : ∀ u : κ → ℝ, ‖G⁻¹ *ᵥ u‖ ≤ M_G * ‖u‖ := fun u ↦ by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hMG_pos.le (norm_nonneg u))]
    intro i
    rw [Real.norm_eq_abs]
    have hi : |∑ j : κ, G⁻¹ i j * u j| ≤ (∑ j : κ, |G⁻¹ i j|) * ‖u‖ := by
      calc |∑ j : κ, G⁻¹ i j * u j|
          ≤ ∑ j : κ, |G⁻¹ i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : κ, |G⁻¹ i j| * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
        _ = (∑ j : κ, |G⁻¹ i j|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
    have hrow : ∑ j : κ, |G⁻¹ i j| ≤ M_G := by
      dsimp [M_G]; linarith [Finset.single_le_sum (f := fun i' : κ ↦ ∑ j : κ, |G⁻¹ i' j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)]
    exact hi.trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg u))
  let r_Y : ℝ := 1 / (8 * M_G * M_A * M_N ^ 2)
  let C_Y : ℝ := 2 * M_G * M_A
  let Δ_Y : ℝ := min (M_N * r_Y) (Real.sqrt (r_Y / (2 * M_G * M_A)))
  have hr_pos : 0 < r_Y := by positivity
  have hCY_nn : 0 ≤ C_Y := by positivity
  refine ⟨Δ_Y, r_Y, C_Y, lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)),
    hr_pos, hCY_nn, fun η hη hη_le ↦ ?_⟩
  let r_η : ℝ := min r_Y (C_Y * ‖η‖ ^ 2)
  have hrη_nn : 0 ≤ r_η := le_min hr_pos.le (by positivity)
  have hrη_le_r : r_η ≤ r_Y := min_le_left _ _
  let T : (κ → ℝ) → (κ → ℝ) := fun w ↦
    -(1 / 2 : ℝ) • (G⁻¹ *ᵥ sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ))
  have hη_le_MNr : ‖η‖ ≤ M_N * r_Y := hη_le.trans (min_le_left _ _)
  have hMNr_small : M_G * M_A * M_N ^ 2 * r_Y = 1 / 8 := by dsimp [r_Y]; field_simp
  have hmaps : MapsTo T (closedBall 0 r_η) (closedBall 0 r_η) :=
    mapsTo_bmNormalRetraction hA hMG_pos hMN_pos hLN_le hLG_le hη_le_MNr
  let fRestr := hmaps.restrict T (closedBall 0 r_η) (closedBall 0 r_η)
  have hcontr : ContractingWith (1 / 2) fRestr := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖T w₁.val - T w₂.val‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖w₁.val - w₂.val‖
    have hw₁ : ‖w₁.val‖ ≤ r_Y := (mem_closedBall_zero_iff.mp w₁.property).trans hrη_le_r
    have hw₂ : ‖w₂.val‖ ≤ r_Y := (mem_closedBall_zero_iff.mp w₂.property).trans hrη_le_r
    have hdiff_T : T w₁.val - T w₂.val = -(1 / 2 : ℝ) • (G⁻¹ *ᵥ
        (sdpLinearMap A ((η + bmNormalMap A Y w₁.val) * (η + bmNormalMap A Y w₁.val)ᵀ) -
          sdpLinearMap A ((η + bmNormalMap A Y w₂.val) * (η + bmNormalMap A Y w₂.val)ᵀ))) := by
      change -(1 / 2 : ℝ) • (G⁻¹ *ᵥ _) - -(1 / 2 : ℝ) • (G⁻¹ *ᵥ _) = _
      rw [← smul_sub, ← mulVec_sub]
    rw [hdiff_T, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hq := sdpLinearMap_quad_norm_sub_le hA
      (η + bmNormalMap A Y w₁.val) (η + bmNormalMap A Y w₂.val)
    rw [show (η + bmNormalMap A Y w₁.val) - (η + bmNormalMap A Y w₂.val) =
      bmNormalMap A Y (w₁.val - w₂.val) by rw [map_sub]; abel] at hq
    have hsum_δ :
        ‖η + bmNormalMap A Y w₁.val‖ + ‖η + bmNormalMap A Y w₂.val‖ ≤ 4 * M_N * r_Y := by
      have h1 := (norm_add_le η (bmNormalMap A Y w₁.val)).trans
        (add_le_add le_rfl ((hLN_le w₁.val).trans (mul_le_mul_of_nonneg_left hw₁ hMN_pos.le)))
      have h2 := (norm_add_le η (bmNormalMap A Y w₂.val)).trans
        (add_le_add le_rfl ((hLN_le w₂.val).trans (mul_le_mul_of_nonneg_left hw₂ hMN_pos.le)))
      linarith
    have hstep2 :
        ‖sdpLinearMap A ((η + bmNormalMap A Y w₁.val) * (η + bmNormalMap A Y w₁.val)ᵀ) -
          sdpLinearMap A ((η + bmNormalMap A Y w₂.val) * (η + bmNormalMap A Y w₂.val)ᵀ)‖ ≤
        M_A * (4 * M_N * r_Y) * (M_N * ‖w₁.val - w₂.val‖) :=
      hq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum_δ hMA_pos.le) (hLN_le _)
        (norm_nonneg _) (by positivity))
    have hm := (hLG_le _).trans (mul_le_mul_of_nonneg_left hstep2 hMG_pos.le)
    have hsimp : (1 / 2) * (M_G * (M_A * (4 * M_N * r_Y) * (M_N * ‖w₁.val - w₂.val‖))) =
        2 * (M_G * M_A * M_N ^ 2 * r_Y) * ‖w₁.val - w₂.val‖ := by ring
    have hm2 := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hsimp, hMNr_small] at hm2
    rw [show ((1 / 2 : NNReal) : ℝ) = 1 / 2 by norm_num]
    linarith [norm_nonneg (w₁.val - w₂.val)]
  have : Nonempty (closedBall (0 : κ → ℝ) r_η) := ⟨⟨0, mem_closedBall_self hrη_nn⟩⟩
  have : CompleteSpace (closedBall (0 : κ → ℝ) r_η) := isClosed_closedBall.completeSpace_coe
  let w : κ → ℝ := (ContractingWith.fixedPoint fRestr hcontr).val
  have hw_ball : ‖w‖ ≤ r_η :=
    mem_closedBall_zero_iff.mp (ContractingWith.fixedPoint fRestr hcontr).property
  have hw_fix : T w = w := congr_arg Subtype.val hcontr.fixedPoint_isFixedPt
  refine ⟨w, ?_, hw_ball.trans hrη_le_r, hw_ball.trans (min_le_right _ _)⟩
  rw [mem_bmManifold_iff]
  have hG_Tw : G *ᵥ w =
      -(1 / 2 : ℝ) • sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ) := by
    calc G *ᵥ w = G *ᵥ T w := by rw [hw_fix]
      _ = -(1 / 2 : ℝ) • (G *ᵥ (G⁻¹ *ᵥ
            sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ))) := by
            dsimp [T]; rw [mulVec_smul]
      _ = -(1 / 2 : ℝ) • sdpLinearMap A ((η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ) := by
            rw [mulVec_mulVec, mul_nonsing_inv G hG_unit, one_mulVec]
  have hN_sym : sdpLinearMap A (bmNormalMap A Y w * Yᵀ + Y * (bmNormalMap A Y w)ᵀ) =
      (2 : ℝ) • (G *ᵥ w) := by
    have ht : (bmNormalMap A Y w * Yᵀ)ᵀ = Y * (bmNormalMap A Y w)ᵀ := by
      rw [transpose_mul, transpose_transpose]
    rw [sdpLinearMap_add, ← ht, sdpLinearMap_transpose hA, two_smul,
      bmNormalMap_apply, Matrix.mul_assoc, ← (bmGramMatrix_quad_and_mulVec hA Y w).2]
  rw [show (Y + η + bmNormalMap A Y w) * (Y + η + bmNormalMap A Y w)ᵀ =
      Y * Yᵀ + (η * Yᵀ + Y * ηᵀ) + (bmNormalMap A Y w * Yᵀ + Y * (bmNormalMap A Y w)ᵀ) +
        (η + bmNormalMap A Y w) * (η + bmNormalMap A Y w)ᵀ by
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel]
  rw [sdpLinearMap_add, sdpLinearMap_add, sdpLinearMap_add, hY,
    show sdpLinearMap A (η * Yᵀ + Y * ηᵀ) = 0 from hη, add_zero, hN_sym, hG_Tw]
  ext k; simp

end GramAndOrthogonal

section TangentEquality

/-- **Tangent-space equality under regularity**: for finite constraint index `κ`, at every regular
feasible point $Y \in \mathrm{bmManifold}\;A\;b\;\tau$ (`IsRegularBMPoint A Y`) with symmetric
$A_k$, the geometric curve tangent set `bmCurveTangent A b Y` equals `bmLinearizedTangent A Y`. -/
theorem bmCurveTangent_eq_bmLinearizedTangent {ι κ τ : Type*} [Fintype ι] [Finite κ] [Fintype τ]
    {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {Y : Matrix ι τ ℝ}
    (hA : ∀ k, (A k).IsSymm) (hY : Y ∈ bmManifold A b τ) (hreg : IsRegularBMPoint A Y) :
    bmCurveTangent A b Y = (bmLinearizedTangent A Y : Set (Matrix ι τ ℝ)) := by
  cases nonempty_fintype κ
  refine Subset.antisymm (bmCurveTangent_subset_bmLinearizedTangent A b Y) fun V hV ↦ ?_
  obtain ⟨Δ_Y, _, C_Y, hΔ_pos, _, hCY_nn, hret⟩ := exists_bmNormalRetraction hA hY hreg
  let t_max : ℝ := Δ_Y / (‖V‖ + 1)
  have ht_pos : 0 < t_max := div_pos hΔ_pos (by linarith [norm_nonneg V])
  have hsmall : ∀ t : ℝ, |t| < t_max → ‖t • V‖ ≤ Δ_Y := fun t ht ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hlt := mul_lt_mul_of_pos_right ht (by linarith [norm_nonneg V] : 0 < ‖V‖ + 1)
    have heq : t_max * (‖V‖ + 1) = Δ_Y := by dsimp [t_max]; field_simp
    rw [heq] at hlt
    nlinarith [abs_nonneg t, norm_nonneg V]
  classical
  let wFun : ℝ → (κ → ℝ) := fun t ↦
    if ht : |t| < t_max then
      Classical.choose (hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) (hsmall t ht))
    else 0
  let γ : ℝ → Matrix ι τ ℝ := fun t ↦ Y + t • V + bmNormalMap A Y (wFun t)
  have hw0 : wFun 0 = 0 := by
    have ht0 : |(0 : ℝ)| < t_max := by simpa using ht_pos
    have hw_eq : wFun 0 = Classical.choose
        (hret ((0 : ℝ) • V) ((bmLinearizedTangent A Y).smul_mem 0 hV) (hsmall 0 ht0)) := by
      simp only [wFun, ht0, ↓reduceDIte]
    have hspec := (Classical.choose_spec
      (hret ((0 : ℝ) • V) ((bmLinearizedTangent A Y).smul_mem 0 hV) (hsmall 0 ht0))).2.2
    rw [← hw_eq, zero_smul, norm_zero, sq, mul_zero, mul_zero] at hspec
    exact norm_le_zero_iff.mp hspec
  refine ⟨γ, by simp [γ, hw0], ?_, ?_⟩
  · refine Metric.eventually_nhds_iff.mpr ⟨t_max, ht_pos, fun t ht ↦ ?_⟩
    have ht' : |t| < t_max := by simpa [Real.dist_eq] using ht
    have hspec := (Classical.choose_spec
      (hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) (hsmall t ht'))).1
    have hw_eq : wFun t = Classical.choose
        (hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) (hsmall t ht')) := by
      simp only [wFun, ht', ↓reduceDIte]
    simpa [γ, hw_eq] using hspec
  · rw [hasDerivAt_matrix_iff]
    intro i r
    have hlin : HasDerivAt (fun t : ℝ ↦ Y i r + t * V i r) (V i r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * V i r) (1 * V i r) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (V i r)
      have h2 := (hasDerivAt_const (0 : ℝ) (Y i r)).fun_add h1
      simpa using h2
    let M_N : ℝ := ∑ k : κ, ‖A k * Y‖
    have hLN_le : ∀ w : κ → ℝ, |bmNormalMap A Y w i r| ≤ M_N * ‖w‖ := fun w ↦ by
      have h1 : |bmNormalMap A Y w i r| ≤ ‖bmNormalMap A Y w‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (bmNormalMap A Y w) i r
      refine h1.trans ?_
      rw [bmNormalMap_eq_sum]
      calc ‖∑ k : κ, w k • (A k * Y)‖
          ≤ ∑ k : κ, ‖w k • (A k * Y)‖ := norm_sum_le _ _
        _ ≤ ∑ k : κ, ‖w‖ * ‖A k * Y‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm w k) (norm_nonneg _)
        _ = M_N * ‖w‖ := by rw [← Finset.mul_sum, mul_comm]
    have hrem : HasDerivAt (fun t : ℝ ↦ bmNormalMap A Y (wFun t) i r) 0 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      let gB : ℝ → ℝ := fun t ↦ M_N * C_Y * ‖V‖ ^ 2 * |t| +
        (if |t| < t_max then 0 else ‖t⁻¹ • bmNormalMap A Y (wFun t) i r‖)
      refine squeeze_zero_norm (a := gB) (fun t ↦ ?_) ?_
      · have hM_nn : 0 ≤ M_N := Finset.sum_nonneg fun k _ ↦ norm_nonneg (A k * Y)
        have h0_val : bmNormalMap A Y (wFun 0) i r = 0 := by rw [hw0, map_zero]; rfl
        change ‖t⁻¹ • (bmNormalMap A Y (wFun (0 + t)) i r - bmNormalMap A Y (wFun 0) i r)‖ ≤ gB t
        rw [zero_add, h0_val, sub_zero]
        by_cases ht : |t| < t_max
        · have hgB : gB t = M_N * C_Y * ‖V‖ ^ 2 * |t| := by simp [gB, ht]
          rw [hgB]
          rcases eq_or_ne t 0 with rfl | hne
          · simp [h0_val]
          · rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
            have hw_eq : wFun t = Classical.choose
                (hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) (hsmall t ht)) := by
              simp only [wFun, ht, ↓reduceDIte]
            have hspec := (Classical.choose_spec
              (hret (t • V) ((bmLinearizedTangent A Y).smul_mem t hV) (hsmall t ht))).2.2
            rw [← hw_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hspec
            have hLN : |bmNormalMap A Y (wFun t) i r| ≤ M_N * (C_Y * (t ^ 2 * ‖V‖ ^ 2)) :=
              (hLN_le (wFun t)).trans (mul_le_mul_of_nonneg_left hspec hM_nn)
            have hm := mul_le_mul_of_nonneg_left hLN (inv_nonneg.mpr (abs_nonneg t))
            have hcancel : |t|⁻¹ * (M_N * (C_Y * (t ^ 2 * ‖V‖ ^ 2))) =
                M_N * C_Y * ‖V‖ ^ 2 * |t| := by
              have hsq : t ^ 2 = |t| * |t| := by rw [← sq_abs, sq]
              have habs_ne : |t| ≠ 0 := abs_ne_zero.mpr hne
              rw [hsq]; field_simp
            rwa [hcancel] at hm
        · have hgB : gB t = M_N * C_Y * ‖V‖ ^ 2 * |t| +
              ‖t⁻¹ • bmNormalMap A Y (wFun t) i r‖ := by simp [gB, ht]
          rw [hgB]
          have hnn : 0 ≤ M_N * C_Y * ‖V‖ ^ 2 * |t| :=
            mul_nonneg (mul_nonneg (mul_nonneg hM_nn ‹0 ≤ C_Y›) (sq_nonneg ‖V‖)) (abs_nonneg t)
          linarith
      · have hzero : Tendsto (fun t : ℝ ↦ M_N * C_Y * ‖V‖ ^ 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ ↦ M_N * C_Y * ‖V‖ ^ 2 * |t|) :=
            continuous_const.mul continuous_abs
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        refine hzero.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) ht_pos)] with t ht
        have ht' : |t| < t_max := by simpa [Real.dist_eq] using ht
        simp [gB, ht']
    simpa [γ, add_zero] using hlin.fun_add hrem

end TangentEquality


end Optimization
