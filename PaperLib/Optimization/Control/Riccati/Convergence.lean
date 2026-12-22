module

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Complex.UnitDiskStability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Topology.Instances.Matrix

/-!
# Exponential Convergence of Riccati Iteration and Time-Varying Schur Linear Recursions

Global exponential convergence of discrete-time Riccati value iteration from arbitrary positive
semidefinite initializations, Loewner monotonicity of detectability, and asymptotic convergence
of time-varying Schur-stable linear matrix recursions on canonical `Matrix` carriers over
$\mathbb{R}$, handling empty index types without extra hypotheses:

1. **Loewner monotonicity of detectability**:
   - `Matrix.exists_mul_eq_of_posSemidef_sub`: Loewner dominance $C_1^\top C_1 \preceq C_2^\top C_2$
     implies left-factorization $M C_2 = C_1$.
   - `Matrix.isDetectable_of_posSemidef_sub` and `Matrix.isDetectable_sqrt_of_posSemidef_sub`:
     detectability is upward closed in the Loewner order on $C^\top C$ and on positive-semidefinite
     state weights $Q$ via `CFC.sqrt Q`.
   - `Matrix.existsUnique_isStabilizingDARE_of_posSemidef`: unique stabilizing DARE solution for any
     `Q.PosSemidef`, `R.PosDef`, stabilizable `(A, B)`, and detectable `(A, CFC.sqrt Q)`.
2. **Global exponential convergence of Riccati value iteration**:
   - `Matrix.posSemidef_joseph_sub_riccatiStep`,
     `Matrix.posSemidef_conj_pow_sub_riccatiIter_sub`, and
     `Matrix.posSemidef_conj_pow_init_sub_riccatiIter_sub`: Joseph upper bound and exponential upper
     Loewner sandwich for `riccatiIter A B Q R P₀`.
   - `Matrix.posSemidef_riccatiIter_sub_riccatiIter_zero` and
     `Matrix.posSemidef_sub_riccatiIter_zero_of_isStabilizingDARE`: lower Loewner comparison with
     zero-initialized value iteration.
   - `Matrix.exists_frobenius_riccatiIter_bound`, `Matrix.tendsto_riccatiIter`, and
     `Matrix.tendsto_lqrGain_riccatiIter`: exponential Frobenius-norm convergence of
     `riccatiIter A B Q R P₀ k` to the unique stabilizing DARE solution `Pstar` and convergence of
     the induced LQR gains from any `P₀.PosSemidef`.
3. **Time-varying Schur-stable linear matrix recursions**:
   - `Matrix.IsSchurStable.tendsto_leftLinearRecursion` and
     `Matrix.IsSchurStable.tendsto_rightLinearRecursion`: asymptotic convergence of
     $X_{k+1} = F_k X_k + G_k$ to $(I - F)^{-1} G$ and $Y_{k+1} = Y_k F_k + G_k$ to
     $G (I - F)^{-1}$ when $F_k \to F$, $G_k \to G$, and `F.IsSchurStable`.
4. **Concrete finite-dimensional witnesses**:
   - `Matrix.isDetectable_sqrt_posSemidef_witness_fin_two`,
     `Matrix.exists_frobenius_riccatiIter_bound_fin_two`, and
     `Matrix.exists_isStabilizingDARE_riccatiIter_zero_not_tendsto_fin_two`: explicit `Fin 2`
     checks and a sharpness counterexample showing that detectability is essential for convergence
     of zero-initialized Riccati iteration even when a stabilizing DARE solution exists.

## Main declarations

- `Matrix.exists_mul_eq_of_posSemidef_sub`, `Matrix.isDetectable_of_posSemidef_sub`,
  `Matrix.isDetectable_sqrt_of_posSemidef_sub`,
  `Matrix.existsUnique_isStabilizingDARE_of_posSemidef`.
- `Matrix.posSemidef_joseph_sub_riccatiStep`, `Matrix.posSemidef_conj_pow_sub_riccatiIter_sub`,
  `Matrix.posSemidef_conj_pow_init_sub_riccatiIter_sub`,
  `Matrix.posSemidef_riccatiIter_sub_riccatiIter_zero`,
  `Matrix.posSemidef_sub_riccatiIter_zero_of_isStabilizingDARE`,
  `Matrix.exists_frobenius_riccatiIter_bound`, `Matrix.tendsto_riccatiIter`,
  `Matrix.tendsto_lqrGain_riccatiIter`.
- `Matrix.IsSchurStable.tendsto_leftLinearRecursion`,
  `Matrix.IsSchurStable.tendsto_rightLinearRecursion`.
- `Matrix.isDetectable_sqrt_posSemidef_witness_fin_two`,
  `Matrix.exists_frobenius_riccatiIter_bound_fin_two`,
  `Matrix.exists_isStabilizingDARE_riccatiIter_zero_not_tendsto_fin_two`.

## References

* Nikolas Koumpis, Anastasios Tsiamis, Dionysios Kalogerias, *State-Output Risk-Constrained
  Quadratic Control of Partially Observed Linear Systems*, arXiv:2204.08548 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

/-! ### Private matrix order, norm, and quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (S *ᵥ x) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma abs_dotProduct_mulVec_le_frobenius {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) : |v ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (v ⬝ᵥ v) := by
  have hrep : M * replicateCol Unit v = replicateCol Unit (M *ᵥ v) := by
    ext a _; simp [mulVec, dotProduct, Matrix.mul_apply]
  have hMv : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := by
    rw [← frobenius_norm_replicateCol (ι := Unit) (M *ᵥ v),
      ← frobenius_norm_replicateCol (ι := Unit) v, ← hrep]
    exact frobenius_norm_mul M (replicateCol Unit v)
  have hcs : |v ⬝ᵥ (M *ᵥ v)| ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (M *ᵥ v)‖ := by
    have hinner : inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (M *ᵥ v)) = v ⬝ᵥ (M *ᵥ v) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinner]
    exact abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 (M *ᵥ v))
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)
  calc |v ⬝ᵥ (M *ᵥ v)|
      ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (M *ᵥ v)‖ := hcs
    _ ≤ ‖WithLp.toLp 2 v‖ * (‖M‖ * ‖WithLp.toLp 2 v‖) := by gcongr
    _ = ‖M‖ * ‖WithLp.toLp 2 v‖ ^ 2 := by ring
    _ = ‖M‖ * (v ⬝ᵥ v) := by rw [hsq]

private lemma frobenius_norm_le_of_isSymm_of_posSemidef_sandwich {n : Type*} [Fintype n]
    [DecidableEq n] {D U L : Matrix n n ℝ} (hD : D.IsSymm)
    (hU : (U - D).PosSemidef) (hL : (D + L).PosSemidef) :
    ‖D‖ ≤ (2 * (Fintype.card n : ℝ)) * (‖U‖ + ‖L‖) := by
  have hquad : ∀ v : n → ℝ, |v ⬝ᵥ (D *ᵥ v)| ≤ (‖U‖ + ‖L‖) * (v ⬝ᵥ v) := fun v ↦ by
    have h1 : v ⬝ᵥ (D *ᵥ v) ≤ v ⬝ᵥ (U *ᵥ v) := by
      have h := posSemidef_quad_nonneg hU v
      rw [sub_mulVec, dotProduct_sub, sub_nonneg] at h; exact h
    have h2 : -(v ⬝ᵥ (L *ᵥ v)) ≤ v ⬝ᵥ (D *ᵥ v) := by
      have h := posSemidef_quad_nonneg hL v
      rw [add_mulVec, dotProduct_add] at h; linarith
    have hUle := (le_abs_self _).trans (abs_dotProduct_mulVec_le_frobenius U v)
    have hLle := (le_abs_self _).trans (abs_dotProduct_mulVec_le_frobenius L v)
    have hv : 0 ≤ v ⬝ᵥ v := star_trivial v ▸ dotProduct_self_star_nonneg v
    rw [abs_le]
    constructor <;> nlinarith [norm_nonneg U, norm_nonneg L, hv]
  have hentry : ∀ i j : n, ‖D i j‖ ≤ 2 * (‖U‖ + ‖L‖) := fun i j ↦ by
    let ei : n → ℝ := Pi.single i 1
    let ej : n → ℝ := Pi.single j 1
    have he_dot : ∀ k : n, (Pi.single k (1 : ℝ) : n → ℝ) ⬝ᵥ Pi.single k 1 = 1 := fun k ↦ by
      simp [dotProduct, Pi.single_apply]
    have h1 := hquad (ei + ej)
    have hpol2 : 4 * D i j =
        (ei + ej) ⬝ᵥ (D *ᵥ (ei + ej)) - (ei - ej) ⬝ᵥ (D *ᵥ (ei - ej)) := by
      have hei : ei ⬝ᵥ (D *ᵥ ei) = D i i := by simp [ei]
      have hej : ej ⬝ᵥ (D *ᵥ ej) = D j j := by simp [ej]
      have hij : ei ⬝ᵥ (D *ᵥ ej) = D i j := by simp [ei, ej]
      have hji : ej ⬝ᵥ (D *ᵥ ei) = D i j := by simp [ei, ej, hD.apply j i]
      rw [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_sub, dotProduct_sub, hei, hej, hij, hji]
      ring
    have hpar : (ei + ej) ⬝ᵥ (ei + ej) + (ei - ej) ⬝ᵥ (ei - ej) = 4 := by
      rw [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_sub,
        dotProduct_sub, he_dot i, he_dot j]
      ring
    have h4 := hquad (ei - ej)
    have h4D : |4 * D i j| ≤ 4 * (‖U‖ + ‖L‖) := by
      rw [hpol2]
      calc |(ei + ej) ⬝ᵥ (D *ᵥ (ei + ej)) - (ei - ej) ⬝ᵥ (D *ᵥ (ei - ej))|
          ≤ |(ei + ej) ⬝ᵥ (D *ᵥ (ei + ej))| + |(ei - ej) ⬝ᵥ (D *ᵥ (ei - ej))| := abs_sub _ _
        _ ≤ (‖U‖ + ‖L‖) * ((ei + ej) ⬝ᵥ (ei + ej)) +
              (‖U‖ + ‖L‖) * ((ei - ej) ⬝ᵥ (ei - ej)) := add_le_add h1 h4
        _ = 4 * (‖U‖ + ‖L‖) := by rw [← mul_add, hpar, mul_comm]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4D
    rw [Real.norm_eq_abs]
    linarith [norm_nonneg U, norm_nonneg L]
  have hsq : ‖D‖ ^ 2 ≤ ((2 * (Fintype.card n : ℝ)) * (‖U‖ + ‖L‖)) ^ 2 := by
    have hfn : ‖D‖ ^ 2 = ∑ i : n, ∑ j : n, ‖D i j‖ ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hfn]
    calc (∑ i : n, ∑ j : n, ‖D i j‖ ^ 2)
        ≤ ∑ _i : n, ∑ _j : n, (2 * (‖U‖ + ‖L‖)) ^ 2 := by
          gcongr with i _ j _; exact hentry i j
      _ = ((2 * (Fintype.card n : ℝ)) * (‖U‖ + ‖L‖)) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma exists_quadratic_pos_bounds {n : Type*} [Fintype n] {Y : Matrix n n ℝ}
    (hY : Y.PosDef) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      (∀ x : n → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Y *ᵥ x)) ∧
      (∀ x : n → ℝ, x ⬝ᵥ (Y *ᵥ x) ≤ β * (x ⬝ᵥ x)) := by
  classical
  obtain ⟨α, β, hα, hβ, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ Y) continuous_const fun _ ↦ hY
  have hnorm_sq : ∀ x : n → ℝ, ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := fun x ↦ by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  exact ⟨α, β, hα, hβ,
    fun x ↦ by simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1,
    fun x ↦ by simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).2⟩

private lemma exists_posSemidef_smul_sub {n : Type*} [Finite n] {Y : Matrix n n ℝ}
    (hY : Y.PosDef) {S : Matrix n n ℝ} (hS : S.PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ (c • Y - S).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨α, _, hα, _, hlo, _⟩ := exists_quadratic_pos_bounds hY
  refine ⟨(‖S‖ + 1) / α, by positivity,
    posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      ((hY.isHermitian.isSymm.smul _).sub hS.isHermitian.isSymm) fun x ↦ ?_⟩
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hSx : x ⬝ᵥ (S *ᵥ x) ≤ ‖S‖ * (x ⬝ᵥ x) :=
    (le_abs_self _).trans (abs_dotProduct_mulVec_le_frobenius S x)
  have hmul : ((‖S‖ + 1) / α) * (α * (x ⬝ᵥ x)) ≤ ((‖S‖ + 1) / α) * (x ⬝ᵥ (Y *ᵥ x)) :=
    mul_le_mul_of_nonneg_left (hlo x) (by positivity)
  have hcancel : ((‖S‖ + 1) / α) * (α * (x ⬝ᵥ x)) = (‖S‖ + 1) * (x ⬝ᵥ x) := by
    field_simp [hα.ne']
  rw [hcancel] at hmul
  have hx0 : 0 ≤ x ⬝ᵥ x := star_trivial x ▸ dotProduct_self_star_nonneg x
  nlinarith

private lemma exists_perturbed_lyapunov_contraction {n : Type*} [Fintype n] [DecidableEq n]
    {F : Matrix n n ℝ} (hF : F.IsSchurStable) {Fk : ℕ → Matrix n n ℝ}
    (hFk : Tendsto Fk atTop (𝓝 F)) :
    ∃ (Y : Matrix n n ℝ) (α ρ : ℝ) (k₀ : ℕ),
      Y.PosDef ∧ 0 < α ∧ ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x : n → ℝ, α * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Y *ᵥ x)) ∧
      (∀ k ≥ k₀, (ρ • Y - (Fk k)ᵀ * Y * Fk k).PosSemidef) := by
  set Y : Matrix n n ℝ := steinSeries F 1
  have hY_pos : Y.PosDef := hF.posDef_steinSeries PosDef.one
  have hY_stein : steinLinearMap F Y = 1 := hF.steinLinearMap_steinSeries 1
  obtain ⟨α, β, hα, hβ, hY_lo, hY_hi⟩ := exists_quadratic_pos_bounds hY_pos
  set δ : ℝ := min (1 / 2) (1 / β)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_invβ : δ ≤ 1 / β := min_le_right _ _
  have hY_contract : ((1 - δ) • Y - Fᵀ * Y * F).PosSemidef := by
    refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
      ((hY_pos.isHermitian.isSymm.smul _).sub
        ((posSemidef_transpose_mul_mul F hY_pos.posSemidef).isHermitian.isSymm)) fun x ↦ ?_
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
    have hdiff := dotProduct_steinLinearMap_mulVec F Y x
    rw [hY_stein, one_mulVec] at hdiff
    have hconj : x ⬝ᵥ ((Fᵀ * Y * F) *ᵥ x) = (F *ᵥ x) ⬝ᵥ (Y *ᵥ (F *ᵥ x)) :=
      dotProduct_transpose_mul_mul_mulVec F Y x
    have hδY : δ * (x ⬝ᵥ (Y *ᵥ x)) ≤ x ⬝ᵥ x := by
      calc δ * (x ⬝ᵥ (Y *ᵥ x))
          ≤ (1 / β) * (β * (x ⬝ᵥ x)) :=
            mul_le_mul hδ_le_invβ (hY_hi x)
              (posSemidef_quad_nonneg hY_pos.posSemidef x) (by positivity)
        _ = x ⬝ᵥ x := by field_simp [hβ.ne']
    linarith
  have hpert_lim : Tendsto (fun k ↦ (Fk k)ᵀ * Y * Fk k - Fᵀ * Y * F) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (Fk k)ᵀ * Y * Fk k) atTop (𝓝 (Fᵀ * Y * F)) :=
      (((continuous_id.matrix_transpose.tendsto F).comp hFk).mul_const Y).mul hFk
    simpa only [sub_self] using h1.sub_const (Fᵀ * Y * F)
  have hpert_norm : Tendsto (fun k ↦ ‖(Fk k)ᵀ * Y * Fk k - Fᵀ * Y * F‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hpert_lim
  have hev : ∀ᶠ k in atTop, ‖(Fk k)ᵀ * Y * Fk k - Fᵀ * Y * F‖ < (δ / 2) * α :=
    (tendsto_order.mp hpert_norm).2 ((δ / 2) * α) (by positivity)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  set ρ : ℝ := 1 - δ / 2
  have hρ_mem : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  refine ⟨Y, α, ρ, k₀, hY_pos, hα, hρ_mem, hY_lo, fun k hk ↦ ?_⟩
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    ((hY_pos.isHermitian.isSymm.smul _).sub
      ((posSemidef_transpose_mul_mul (Fk k) hY_pos.posSemidef).isHermitian.isSymm)) fun x ↦ ?_
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  have hbase : x ⬝ᵥ ((Fᵀ * Y * F) *ᵥ x) ≤ (1 - δ) * (x ⬝ᵥ (Y *ᵥ x)) := by
    have h := posSemidef_quad_nonneg hY_contract x
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h
    exact h
  have herr : x ⬝ᵥ (((Fk k)ᵀ * Y * Fk k - Fᵀ * Y * F) *ᵥ x) ≤
      ((δ / 2) * α) * (x ⬝ᵥ x) := by
    have hle := (le_abs_self _).trans
      (abs_dotProduct_mulVec_le_frobenius ((Fk k)ᵀ * Y * Fk k - Fᵀ * Y * F) x)
    have hx0 : 0 ≤ x ⬝ᵥ x := star_trivial x ▸ dotProduct_self_star_nonneg x
    exact hle.trans (mul_le_mul_of_nonneg_right (hk₀ k hk).le hx0)
  rw [sub_mulVec, dotProduct_sub] at herr
  have hδα : ((δ / 2) * α) * (x ⬝ᵥ x) ≤ (δ / 2) * (x ⬝ᵥ (Y *ᵥ x)) := by
    have := mul_le_mul_of_nonneg_left (hY_lo x) (by linarith : (0 : ℝ) ≤ δ / 2)
    linarith
  dsimp only [ρ]
  linarith

end PrivateHelpers

/-! ### Loewner monotonicity of detectability -/

section LoewnerDetectability

section
variable {n p₁ p₂ : Type*} [Finite n] [Fintype p₁] [Fintype p₂]

/-- **Loewner dominance implies left-factorization**: if $C_1^\top C_1 \preceq C_2^\top C_2$ in
the Loewner order, then there exists a matrix `M : Matrix p₁ p₂ ℝ` such that `M * C₂ = C₁`. -/
theorem exists_mul_eq_of_posSemidef_sub
    {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ}
    (hsub : (C₂ᵀ * C₂ - C₁ᵀ * C₁).PosSemidef) :
    ∃ M : Matrix p₁ p₂ ℝ, M * C₂ = C₁ := by
  classical
  have := Fintype.ofFinite n
  have hker : LinearMap.ker C₂.mulVecLin ≤ LinearMap.ker C₁.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    have hq : 0 ≤ x ⬝ᵥ ((C₂ᵀ * C₂ - C₁ᵀ * C₁) *ᵥ x) := posSemidef_quad_nonneg hsub x
    have hc2 : x ⬝ᵥ ((C₂ᵀ * C₂) *ᵥ x) = (C₂ *ᵥ x) ⬝ᵥ (C₂ *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hc1 : x ⬝ᵥ ((C₁ᵀ * C₁) *ᵥ x) = (C₁ *ᵥ x) ⬝ᵥ (C₁ *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [sub_mulVec, dotProduct_sub, hc2, hc1, hx, dotProduct_zero, zero_sub, neg_nonneg] at hq
    have h0 : (C₁ *ᵥ x) ⬝ᵥ (C₁ *ᵥ x) = 0 :=
      le_antisymm hq (star_trivial (C₁ *ᵥ x) ▸ dotProduct_self_star_nonneg (C₁ *ᵥ x))
    exact dotProduct_self_eq_zero.mp h0
  obtain ⟨r, hr⟩ :=
    (LinearMap.rangeRestrict C₂.mulVecLin).exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict C₂.mulVecLin)
  obtain ⟨π, hπ⟩ := (LinearMap.range C₂.mulVecLin).exists_isCompl
  let proj : (p₂ → ℝ) →ₗ[ℝ] LinearMap.range C₂.mulVecLin :=
    (LinearMap.range C₂.mulVecLin).projectionOnto π hπ
  let f : (p₂ → ℝ) →ₗ[ℝ] (p₁ → ℝ) := (C₁.mulVecLin.comp r).comp proj
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  have hvec : ∀ x : n → ℝ, (LinearMap.toMatrix' f * C₂) *ᵥ x = C₁ *ᵥ x := fun x ↦ by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have hmem : C₂ *ᵥ x ∈ LinearMap.range C₂.mulVecLin := ⟨x, rfl⟩
    have hproj : proj (C₂ *ᵥ x) = ⟨C₂ *ᵥ x, hmem⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hπ hmem
    have hr_eq : C₂.mulVecLin (r ⟨C₂ *ᵥ x, hmem⟩) = C₂ *ᵥ x :=
      congrArg Subtype.val (LinearMap.congr_fun hr ⟨C₂ *ᵥ x, hmem⟩)
    have hdiff_ker : r ⟨C₂ *ᵥ x, hmem⟩ - x ∈ LinearMap.ker C₂.mulVecLin := by
      rw [LinearMap.mem_ker, map_sub, hr_eq, mulVecLin_apply, sub_self]
    have hC1_eq : C₁.mulVecLin (r ⟨C₂ *ᵥ x, hmem⟩) = C₁.mulVecLin x :=
      sub_eq_zero.mp (by simpa [LinearMap.mem_ker, map_sub] using hker hdiff_ker)
    dsimp only [f]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj, hC1_eq, mulVecLin_apply]
  ext i j
  have hcol := congrFun (hvec (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using hcol

end

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Loewner monotonicity of detectability**: if `(C₂ᵀ * C₂ - C₁ᵀ * C₁).PosSemidef` and
`IsDetectable A C₁`, then `IsDetectable A C₂`. -/
theorem isDetectable_of_posSemidef_sub {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂]
    {A : Matrix n n ℝ} {C₁ : Matrix p₁ n ℝ} {C₂ : Matrix p₂ n ℝ}
    (hsub : (C₂ᵀ * C₂ - C₁ᵀ * C₁).PosSemidef) (hdet : IsDetectable A C₁) :
    IsDetectable A C₂ := by
  obtain ⟨M, hM⟩ := exists_mul_eq_of_posSemidef_sub hsub
  obtain ⟨L₁, hL₁⟩ := isDetectable_iff.mp hdet
  refine isDetectable_iff.mpr ⟨L₁ * M, ?_⟩
  rwa [Matrix.mul_assoc, hM]

/-- **Loewner monotonicity of detectability for matrix square roots**: if `Q₁.PosSemidef`,
`Q₂.PosSemidef`, `(Q₂ - Q₁).PosSemidef`, and `IsDetectable A (CFC.sqrt Q₁)`, then
`IsDetectable A (CFC.sqrt Q₂)`. -/
theorem isDetectable_sqrt_of_posSemidef_sub
    {A Q₁ Q₂ : Matrix n n ℝ} (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef)
    (hsub : (Q₂ - Q₁).PosSemidef) (hdet : IsDetectable A (CFC.sqrt Q₁)) :
    IsDetectable A (CFC.sqrt Q₂) := by
  have h1 : (CFC.sqrt Q₁)ᵀ * CFC.sqrt Q₁ = Q₁ := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₁)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q₁ hQ₁.nonneg
  have h2 : (CFC.sqrt Q₂)ᵀ * CFC.sqrt Q₂ = Q₂ := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₂)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q₂ hQ₂.nonneg
  refine isDetectable_of_posSemidef_sub ?_ hdet
  rwa [h2, h1]

/-- **Existence and uniqueness of the stabilizing DARE solution for any positive-semidefinite state
weight `Q`**: if `Q.PosSemidef`, `R.PosDef`, `(A, B)` is stabilizable, and `(A, CFC.sqrt Q)` is
detectable, then there exists a unique `P : Matrix n n ℝ` satisfying
`IsStabilizingDARE A B Q R P`. -/
theorem existsUnique_isStabilizingDARE_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : IsStabilizable A B)
    (hdet : IsDetectable A (CFC.sqrt Q)) :
    ∃! P : Matrix n n ℝ, IsStabilizingDARE A B Q R P := by
  have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  simpa [hfac] using existsUnique_isStabilizingDARE hR hstab hdet

end LoewnerDetectability

/-! ### Global exponential convergence of Riccati value iteration -/

section RiccatiConvergence

section
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Joseph upper bound for `riccatiStep`**: for any positive-semidefinite `Q, P`, positive
definite `R`, and arbitrary feedback gain `K`,
$(A - B K)^\top P (A - B K) + Q + K^\top R K \succeq \mathcal{T}_{A, B, Q, R}(P)$. -/
theorem posSemidef_joseph_sub_riccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) (K : Matrix m n ℝ) :
    ((A - B * K)ᵀ * P * (A - B * K) + Q + Kᵀ * R * K - riccatiStep A B Q R P).PosSemidef := by
  have hj := lqr_matrix_joseph_completion_of_squares A B hQ hR hP K
  have hdiff : (A - B * K)ᵀ * P * (A - B * K) + Q + Kᵀ * R * K - riccatiStep A B Q R P =
      (K - lqrGain A B R P)ᵀ * lqrControlHessian B R P * (K - lqrGain A B R P) := by
    have heq : (A - B * K)ᵀ * P * (A - B * K) + Q + Kᵀ * R * K =
        Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by abel
    rw [heq, hj, add_sub_cancel_left]
  rw [hdiff]
  exact posSemidef_transpose_mul_mul (K - lqrGain A B R P)
    (posDef_lqrControlHessian B hR hP).posSemidef

/-- Any positive-semidefinite initialization `P₀` dominates the zero-initialized Riccati iteration
in the Loewner order at every step `k`. -/
theorem posSemidef_riccatiIter_sub_riccatiIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (riccatiIter A B Q R P₀ k - riccatiIter A B Q R 0 k).PosSemidef := by
  induction k with
  | zero => simpa using hP₀
  | succ k ih =>
    rw [riccatiIter_succ, riccatiIter_succ]
    exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
      (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) ih

private lemma posSemidef_conj_sub_riccatiStep_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef) :
    let A₁ := A - B * lqrGain A B R P₁
    (A₁ᵀ * (P₂ - P₁) * A₁ - (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁)).PosSemidef := by
  intro A₁
  set K₁ := lqrGain A B R P₁
  have hj₁ := riccatiStep_eq_joseph A B hQ hR hP₁
  have hstep₂ := posSemidef_joseph_sub_riccatiStep A B hQ hR hP₂ K₁
  have heq : A₁ᵀ * (P₂ - P₁) * A₁ - (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁) =
      A₁ᵀ * P₂ * A₁ + Q + K₁ᵀ * R * K₁ - riccatiStep A B Q R P₂ := by
    rw [Matrix.mul_sub A₁ᵀ P₂ P₁, Matrix.sub_mul (A₁ᵀ * P₂) (A₁ᵀ * P₁) A₁, hj₁]
    abel
  rw [heq]
  exact hstep₂

private lemma tendsto_lqrGain_of_tendsto {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ lqrGain A B R (P k)) atTop (𝓝 (lqrGain A B R Pstar)) := by
  have hSinv : ContinuousAt (fun M ↦ (lqrControlHessian B R M)⁻¹) Pstar := by
    simp only [lqrControlHessian_def]
    exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const)).continuousAt.matrix_inv (posDef_lqrControlHessian B hR hPstar).det_pos.ne'
  have hg : Continuous fun p : Matrix m m ℝ × Matrix n n ℝ ↦ p.1 * (Bᵀ * p.2 * A) :=
    continuous_fst.matrix_mul
      ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const)
  simpa only [Function.comp_def, lqrGain_def] using
    (hg.tendsto ((lqrControlHessian B R Pstar)⁻¹, Pstar)).comp
      ((hSinv.tendsto.comp hlim).prodMk_nhds hlim)

end

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Sharp upper exponential Loewner sandwich** along the stabilizing closed-loop matrix
`Astar := A - B * lqrGain A B R Pstar`: for every `k : ℕ`,
`riccatiIter A B Q R P₀ k - Pstar ≤ (Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k)`. -/
theorem posSemidef_conj_pow_sub_riccatiIter_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hPstar : IsStabilizingDARE A B Q R Pstar) (k : ℕ) :
    let Astar := A - B * lqrGain A B R Pstar
    ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k) -
      (riccatiIter A B Q R P₀ k - Pstar)).PosSemidef := by
  intro Astar
  obtain ⟨hPstar_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hPstar
  set Kstar := lqrGain A B R Pstar
  have hstein : Pstar = Astarᵀ * Pstar * Astar + Q + Kstarᵀ * R * Kstar := by
    have hs := steinLinearMap_of_dare hQ hR hPstar_psd hdare
    rw [steinLinearMap_apply] at hs
    calc Pstar = Q + Kstarᵀ * R * Kstar + Astarᵀ * Pstar * Astar := eq_add_of_sub_eq hs
      _ = Astarᵀ * Pstar * Astar + Q + Kstarᵀ * R * Kstar := by abel
  induction k with
  | zero =>
    simp [PosSemidef.zero]
  | succ k ih =>
    have hPk_psd : (riccatiIter A B Q R P₀ k).PosSemidef :=
      posSemidef_riccatiIter A B hQ hR hP₀ k
    have hstep_ub := posSemidef_joseph_sub_riccatiStep A B hQ hR hPk_psd Kstar
    have hstep : (Astarᵀ * (riccatiIter A B Q R P₀ k - Pstar) * Astar -
        (riccatiIter A B Q R P₀ (k + 1) - Pstar)).PosSemidef := by
      have heq : Astarᵀ * (riccatiIter A B Q R P₀ k - Pstar) * Astar -
          (riccatiIter A B Q R P₀ (k + 1) - Pstar) =
          Astarᵀ * riccatiIter A B Q R P₀ k * Astar + Q + Kstarᵀ * R * Kstar -
            riccatiStep A B Q R (riccatiIter A B Q R P₀ k) := by
        rw [riccatiIter_succ, Matrix.mul_sub Astarᵀ (riccatiIter A B Q R P₀ k) Pstar,
          Matrix.sub_mul (Astarᵀ * riccatiIter A B Q R P₀ k) (Astarᵀ * Pstar) Astar]
        nth_rw 2 [hstein]
        abel
      rw [heq]
      exact hstep_ub
    have hconj : (Astarᵀ * ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k) -
        (riccatiIter A B Q R P₀ k - Pstar)) * Astar).PosSemidef :=
      posSemidef_transpose_mul_mul Astar ih
    have hdecomp : (Astarᵀ ^ (k + 1)) * (P₀ - Pstar) * (Astar ^ (k + 1)) -
        (riccatiIter A B Q R P₀ (k + 1) - Pstar) =
        Astarᵀ * ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k) -
          (riccatiIter A B Q R P₀ k - Pstar)) * Astar +
        (Astarᵀ * (riccatiIter A B Q R P₀ k - Pstar) * Astar -
          (riccatiIter A B Q R P₀ (k + 1) - Pstar)) := by
      have hpow_eq : (Astarᵀ ^ (k + 1)) * (P₀ - Pstar) * (Astar ^ (k + 1)) =
          Astarᵀ * ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k)) * Astar := by
        rw [pow_succ' Astarᵀ k, pow_succ Astar k]
        simp only [Matrix.mul_assoc]
      have hconj_eq : Astarᵀ * ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k) -
            (riccatiIter A B Q R P₀ k - Pstar)) * Astar =
          Astarᵀ * ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k)) * Astar -
            Astarᵀ * (riccatiIter A B Q R P₀ k - Pstar) * Astar := by
        rw [Matrix.mul_sub Astarᵀ, Matrix.sub_mul _ _ Astar]
      rw [hpow_eq, hconj_eq]
      abel
    rw [hdecomp]
    exact hconj.add hstep

/-- **Positive-initial-condition upper exponential Loewner sandwich**: for every `k : ℕ`,
`riccatiIter A B Q R P₀ k - Pstar ≤ (Astarᵀ ^ k) * P₀ * (Astar ^ k)`. -/
theorem posSemidef_conj_pow_init_sub_riccatiIter_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hPstar : IsStabilizingDARE A B Q R Pstar) (k : ℕ) :
    let Astar := A - B * lqrGain A B R Pstar
    ((Astarᵀ ^ k) * P₀ * (Astar ^ k) - (riccatiIter A B Q R P₀ k - Pstar)).PosSemidef := by
  intro Astar
  have h1 := posSemidef_conj_pow_sub_riccatiIter_sub hQ hR hP₀ hPstar k
  have h2 : ((Astarᵀ ^ k) * Pstar * (Astar ^ k)).PosSemidef := by
    rw [← transpose_pow]
    exact posSemidef_transpose_mul_mul (Astar ^ k) (isStabilizingDARE_iff.mp hPstar).1
  have hdecomp : (Astarᵀ ^ k) * P₀ * (Astar ^ k) - (riccatiIter A B Q R P₀ k - Pstar) =
      ((Astarᵀ ^ k) * (P₀ - Pstar) * (Astar ^ k) - (riccatiIter A B Q R P₀ k - Pstar)) +
        (Astarᵀ ^ k) * Pstar * (Astar ^ k) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdecomp]
  exact h1.add h2

/-- Every stabilizing DARE solution `Pstar` dominates the zero-initialized Riccati iteration
`riccatiIter A B Q R 0 k` in the Loewner order. -/
theorem posSemidef_sub_riccatiIter_zero_of_isStabilizingDARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPstar : IsStabilizingDARE A B Q R Pstar) (k : ℕ) :
    (Pstar - riccatiIter A B Q R 0 k).PosSemidef := by
  obtain ⟨hPstar_psd, hdare, -⟩ := isStabilizingDARE_iff.mp hPstar
  induction k with
  | zero => simpa using hPstar_psd
  | succ k ih =>
    rw [riccatiIter_succ, ← hdare]
    exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
      (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) ih

/-- **Global exponential Frobenius-norm convergence of Riccati value iteration**: under
`Q.PosSemidef`, `R.PosDef`, `IsStabilizable A B`, and `IsDetectable A (CFC.sqrt Q)`, for ANY
positive-semidefinite initialization `P₀.PosSemidef` and the unique stabilizing DARE solution
`Pstar`, there exist `C > 0` and `γ ∈ (0, 1)` such that
`‖riccatiIter A B Q R P₀ k - Pstar‖ ≤ C * γ ^ k` for all `k : ℕ`. -/
theorem exists_frobenius_riccatiIter_bound {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A (CFC.sqrt Q))
    (hPstar : IsStabilizingDARE A B Q R Pstar) :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖riccatiIter A B Q R P₀ k - Pstar‖ ≤ C * γ ^ k := by
  have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hZstar_stab : IsStabilizingDARE A B Q R (loewnerLim (riccatiIter A B Q R 0)) := by
    simpa [hfac] using isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet
  have hZstar_eq : loewnerLim (riccatiIter A B Q R 0) = Pstar :=
    eq_of_isStabilizingDARE hQ hR hZstar_stab hPstar
  set Z : ℕ → Matrix n n ℝ := riccatiIter A B Q R 0
  have hZ_lim : Tendsto Z atTop (𝓝 Pstar) := by
    rw [← hZstar_eq]
    exact tendsto_riccatiIter_zero hQ hR hstab
  obtain ⟨hPstar_psd, hdare, hAstar_stab⟩ := isStabilizingDARE_iff.mp hPstar
  set Kstar := lqrGain A B R Pstar
  set Astar := A - B * Kstar
  set Ak : ℕ → Matrix n n ℝ := fun k ↦ A - B * lqrGain A B R (Z k)
  have hmul_lim : Tendsto (fun k ↦ B * lqrGain A B R (Z k)) atTop (𝓝 (B * Kstar)) :=
    ((continuous_const.matrix_mul continuous_id).tendsto Kstar).comp
      (tendsto_lqrGain_of_tendsto hR hPstar_psd hZ_lim)
  have hAk_lim : Tendsto Ak atTop (𝓝 Astar) := tendsto_const_nhds.sub hmul_lim
  obtain ⟨Y, α, ρ, k₀, hY_pos, hα, hρ_mem, hY_lo, hAk_contract⟩ :=
    exists_perturbed_lyapunov_contraction hAstar_stab hAk_lim
  -- Step inequality for Z_k: Pstar - Z_{k+1} ≤ Ak_kᵀ (Pstar - Z_k) Ak_k
  have hZ_step : ∀ k : ℕ, ((Ak k)ᵀ * (Pstar - Z k) * Ak k - (Pstar - Z (k + 1))).PosSemidef := by
    intro k
    have hstep := posSemidef_conj_sub_riccatiStep_sub (A := A) (B := B) hQ hR
      (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) hPstar_psd
    simpa only [hdare, Z, Ak, riccatiIter_succ] using hstep
  -- Find c₀ > 0 such that Pstar - Z k₀ ≤ c₀ • Y, then induct for k ≥ k₀
  obtain ⟨c₀, hc₀_pos, hc₀_ub⟩ := exists_posSemidef_smul_sub hY_pos
    (posSemidef_sub_riccatiIter_zero_of_isStabilizingDARE hQ hR hPstar k₀)
  have hZ_tail : ∀ j : ℕ, ((c₀ * ρ ^ j) • Y - (Pstar - Z (k₀ + j))).PosSemidef := by
    intro j
    induction j with
    | zero => simpa using hc₀_ub
    | succ j ih =>
      have h1 : ((c₀ * ρ ^ j) • ((Ak (k₀ + j))ᵀ * Y * Ak (k₀ + j)) -
          (Ak (k₀ + j))ᵀ * (Pstar - Z (k₀ + j)) * Ak (k₀ + j)).PosSemidef := by
        have hconj := posSemidef_transpose_mul_mul (Ak (k₀ + j)) ih
        rwa [Matrix.mul_sub (Ak (k₀ + j))ᵀ, Matrix.sub_mul _ _ (Ak (k₀ + j)),
          Matrix.mul_smul, Matrix.smul_mul] at hconj
      have h2 : ((c₀ * ρ ^ (j + 1)) • Y -
          (c₀ * ρ ^ j) • ((Ak (k₀ + j))ᵀ * Y * Ak (k₀ + j))).PosSemidef := by
        have hmul : 0 ≤ c₀ * ρ ^ j := by have := hρ_mem.1; positivity
        have hsc := (hAk_contract (k₀ + j) (Nat.le_add_right k₀ j)).smul hmul
        rwa [smul_sub, smul_smul, mul_assoc, ← pow_succ] at hsc
      have h3 := hZ_step (k₀ + j)
      have hadd : (c₀ * ρ ^ (j + 1)) • Y - (Pstar - Z (k₀ + (j + 1))) =
          ((c₀ * ρ ^ (j + 1)) • Y - (c₀ * ρ ^ j) • ((Ak (k₀ + j))ᵀ * Y * Ak (k₀ + j))) +
          ((c₀ * ρ ^ j) • ((Ak (k₀ + j))ᵀ * Y * Ak (k₀ + j)) -
            (Ak (k₀ + j))ᵀ * (Pstar - Z (k₀ + j)) * Ak (k₀ + j)) +
          ((Ak (k₀ + j))ᵀ * (Pstar - Z (k₀ + j)) * Ak (k₀ + j) - (Pstar - Z (k₀ + j + 1))) := by
        rw [Nat.add_assoc]; abel
      rw [hadd]
      exact (h2.add h1).add h3
  -- Extend lower bound to all k : ℕ using c₁ • Y ≥ Pstar ≥ Pstar - Z k
  obtain ⟨c₁, hc₁_pos, hc₁_ub⟩ := exists_posSemidef_smul_sub hY_pos hPstar_psd
  set cZ : ℝ := max (c₀ / ρ ^ k₀) (c₁ / ρ ^ k₀)
  have hcZ_pos : 0 < cZ := lt_of_lt_of_le (by have := hρ_mem.1; positivity) (le_max_left _ _)
  have hZ_all : ∀ k : ℕ, ((cZ * ρ ^ k) • Y - (Pstar - Z k)).PosSemidef := fun k ↦ by
    by_cases hk : k₀ ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hcoef : c₀ * ρ ^ j ≤ cZ * ρ ^ (k₀ + j) := by
        have hpow : ρ ^ (k₀ + j) = ρ ^ k₀ * ρ ^ j := pow_add ρ k₀ j
        have hρ0 : 0 < ρ ^ k₀ := pow_pos hρ_mem.1 k₀
        have hc0_le : c₀ / ρ ^ k₀ ≤ cZ := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hc0_le (pow_nonneg hρ_mem.1.le (k₀ + j))
        rw [hpow] at hmul ⊢
        have hsimp : c₀ / ρ ^ k₀ * (ρ ^ k₀ * ρ ^ j) = c₀ * ρ ^ j := by
          field_simp [hρ0.ne']
        linarith
      have hdiff := (hY_pos.posSemidef.smul (sub_nonneg.mpr hcoef)).add (hZ_tail j)
      have heq : (cZ * ρ ^ (k₀ + j) - c₀ * ρ ^ j) • Y + ((c₀ * ρ ^ j) • Y - (Pstar - Z (k₀ + j))) =
          (cZ * ρ ^ (k₀ + j)) • Y - (Pstar - Z (k₀ + j)) := by
        rw [sub_smul]; abel
      rwa [heq] at hdiff
    · have hklt : k ≤ k₀ := (Nat.lt_of_not_ge hk).le
      have hpow_ge : ρ ^ k₀ ≤ ρ ^ k := pow_le_pow_of_le_one hρ_mem.1.le hρ_mem.2.le hklt
      have hρ0 : 0 < ρ ^ k₀ := pow_pos hρ_mem.1 k₀
      have hcoef : c₁ ≤ cZ * ρ ^ k := by
        have hc1_le : c₁ / ρ ^ k₀ ≤ cZ := le_max_right _ _
        have h1 : c₁ / ρ ^ k₀ * ρ ^ k₀ ≤ cZ * ρ ^ k₀ :=
          mul_le_mul_of_nonneg_right hc1_le hρ0.le
        have h2 : cZ * ρ ^ k₀ ≤ cZ * ρ ^ k := mul_le_mul_of_nonneg_left hpow_ge hcZ_pos.le
        have hsimp : c₁ / ρ ^ k₀ * ρ ^ k₀ = c₁ := div_mul_cancel₀ c₁ hρ0.ne'
        linarith
      have hZk_psd : (Z k).PosSemidef := posSemidef_riccatiIter A B hQ hR PosSemidef.zero k
      have hdiff := ((hY_pos.posSemidef.smul (sub_nonneg.mpr hcoef)).add hc₁_ub).add hZk_psd
      have heq : (cZ * ρ ^ k - c₁) • Y + (c₁ • Y - Pstar) + Z k =
          (cZ * ρ ^ k) • Y - (Pstar - Z k) := by
        rw [sub_smul]; abel
      rwa [heq] at hdiff
  -- Combine upper and lower sandwiches via Frobenius norm
  obtain ⟨CA, hCA_pos, γA, hγA_mem, hApow⟩ := hAstar_stab.exists_frobenius_pow_bound
  set γ : ℝ := max (γA ^ 2) ρ
  have hγA_sq_mem : γA ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hγA_mem.1, by nlinarith [hγA_mem.1, hγA_mem.2]⟩
  have hγ_mem : γ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hγA_sq_mem.1 (le_max_left _ _), max_lt hγA_sq_mem.2 hρ_mem.2⟩
  set C : ℝ := 2 * (Fintype.card n : ℝ) * (CA ^ 2 * ‖P₀‖ + cZ * ‖Y‖) + 1
  refine ⟨C, by positivity, γ, hγ_mem, fun k ↦ ?_⟩
  set U : Matrix n n ℝ := (Astarᵀ ^ k) * P₀ * (Astar ^ k)
  set L : Matrix n n ℝ := (cZ * ρ ^ k) • Y
  set D : Matrix n n ℝ := riccatiIter A B Q R P₀ k - Pstar
  have hU_psd : (U - D).PosSemidef :=
    posSemidef_conj_pow_init_sub_riccatiIter_sub hQ hR hP₀ hPstar k
  have hL_psd : (D + L).PosSemidef := by
    have h1 := posSemidef_riccatiIter_sub_riccatiIter_zero A B hQ hR hP₀ k
    have h2 := hZ_all k
    have heq : (riccatiIter A B Q R P₀ k - Z k) + (L - (Pstar - Z k)) = D + L := by
      dsimp only [D, L, Z]; abel
    rw [← heq]
    exact h1.add h2
  have hD_symm : D.IsSymm :=
    (posSemidef_riccatiIter A B hQ hR hP₀ k).isHermitian.isSymm.sub hPstar_psd.isHermitian.isSymm
  have hD_le := frobenius_norm_le_of_isSymm_of_posSemidef_sandwich hD_symm hU_psd hL_psd
  have hU_norm : ‖U‖ ≤ (CA ^ 2 * ‖P₀‖) * γ ^ k := by
    have hAt : Astarᵀ ^ k = (Astar ^ k)ᵀ := (transpose_pow Astar k).symm
    have hpow_le : (γA ^ 2) ^ k ≤ γ ^ k :=
      pow_le_pow_left₀ hγA_sq_mem.1.le (le_max_left _ _) k
    calc ‖U‖
        ≤ ‖(Astarᵀ ^ k) * P₀‖ * ‖Astar ^ k‖ := frobenius_norm_mul _ _
      _ ≤ ‖Astarᵀ ^ k‖ * ‖P₀‖ * ‖Astar ^ k‖ := by gcongr; exact frobenius_norm_mul _ _
      _ = ‖Astar ^ k‖ * ‖P₀‖ * ‖Astar ^ k‖ := by rw [hAt, frobenius_norm_transpose]
      _ ≤ (CA * γA ^ k) * ‖P₀‖ * (CA * γA ^ k) := by
          have hCAk : 0 ≤ CA * γA ^ k := by have := hγA_mem.1; positivity
          gcongr <;> exact hApow k
      _ = (CA ^ 2 * ‖P₀‖) * (γA ^ 2) ^ k := by ring
      _ ≤ (CA ^ 2 * ‖P₀‖) * γ ^ k :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hL_norm : ‖L‖ ≤ (cZ * ‖Y‖) * γ ^ k := by
    have hpow_le : ρ ^ k ≤ γ ^ k := pow_le_pow_left₀ hρ_mem.1.le (le_max_right _ _) k
    have hnn : 0 ≤ cZ * ρ ^ k := by have := hρ_mem.1; positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
    calc cZ * ρ ^ k * ‖Y‖ = (cZ * ‖Y‖) * ρ ^ k := by ring
      _ ≤ (cZ * ‖Y‖) * γ ^ k := mul_le_mul_of_nonneg_left hpow_le (by positivity)
  calc ‖D‖
      ≤ (2 * (Fintype.card n : ℝ)) * (‖U‖ + ‖L‖) := hD_le
    _ ≤ (2 * (Fintype.card n : ℝ)) * ((CA ^ 2 * ‖P₀‖) * γ ^ k + (cZ * ‖Y‖) * γ ^ k) := by
        gcongr
    _ = (2 * (Fintype.card n : ℝ) * (CA ^ 2 * ‖P₀‖ + cZ * ‖Y‖)) * γ ^ k := by ring
    _ ≤ C * γ ^ k := by
        have hγk : 0 ≤ γ ^ k := pow_nonneg hγ_mem.1.le k
        dsimp only [C]
        nlinarith

/-- **Global convergence of Riccati value iteration**: under `Q.PosSemidef`, `R.PosDef`,
`IsStabilizable A B`, and `IsDetectable A (CFC.sqrt Q)`, `riccatiIter A B Q R P₀` converges to the
unique stabilizing DARE solution `Pstar` from any `P₀.PosSemidef`. -/
theorem tendsto_riccatiIter {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A (CFC.sqrt Q))
    (hPstar : IsStabilizingDARE A B Q R Pstar) :
    Tendsto (riccatiIter A B Q R P₀) atTop (𝓝 Pstar) := by
  obtain ⟨C, -, γ, hγ, hbound⟩ :=
    exists_frobenius_riccatiIter_bound hQ hR hP₀ hstab hdet hPstar
  have hdiff : Tendsto (fun k ↦ riccatiIter A B Q R P₀ k - Pstar) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).const_mul C
  simpa using hdiff.add_const Pstar

/-- **Global convergence of the LQR feedback gains along Riccati value iteration**: under
`Q.PosSemidef`, `R.PosDef`, `IsStabilizable A B`, and `IsDetectable A (CFC.sqrt Q)`, the gains
`lqrGain A B R (riccatiIter A B Q R P₀ k)` converge to `lqrGain A B R Pstar` from any
`P₀.PosSemidef`. -/
theorem tendsto_lqrGain_riccatiIter {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₀ Pstar : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₀ : P₀.PosSemidef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A (CFC.sqrt Q))
    (hPstar : IsStabilizingDARE A B Q R Pstar) :
    Tendsto (fun k ↦ lqrGain A B R (riccatiIter A B Q R P₀ k)) atTop
      (𝓝 (lqrGain A B R Pstar)) :=
  tendsto_lqrGain_of_tendsto hR (isStabilizingDARE_iff.mp hPstar).1
    (tendsto_riccatiIter hQ hR hP₀ hstab hdet hPstar)

end RiccatiConvergence

/-! ### Time-varying Schur-stable linear matrix recursions -/

section SchurNeumannAndRecursions

variable {n p : Type*} [Fintype n] [DecidableEq n]

/-- **Asymptotic convergence of time-varying left linear matrix recursions**: if `F` is Schur
stable, `Fk → F`, `Gk → G`, and `X (k + 1) = Fk k * X k + Gk k` for all `k`, then
`X k → (1 - F)⁻¹ * G`. -/
theorem IsSchurStable.tendsto_leftLinearRecursion
    {F : Matrix n n ℝ} (hF : F.IsSchurStable)
    {Fk : ℕ → Matrix n n ℝ} {Gk : ℕ → Matrix n p ℝ} {G : Matrix n p ℝ}
    {X : ℕ → Matrix n p ℝ}
    (hFk : Tendsto Fk atTop (𝓝 F)) (hGk : Tendsto Gk atTop (𝓝 G))
    (hrec : ∀ k : ℕ, X (k + 1) = Fk k * X k + Gk k) :
    Tendsto X atTop (𝓝 ((1 - F)⁻¹ * G)) := by
  set Xstar : Matrix n p ℝ := (1 - F)⁻¹ * G
  have hfix : Xstar = F * Xstar + G := by
    have h1 : (1 - F) * Xstar = G := by
      dsimp only [Xstar]
      rw [← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (1 - F) ((isUnit_iff_isUnit_det _).mp hF.isUnit_one_sub),
        Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    exact eq_add_of_sub_eq' h1
  set E : ℕ → Matrix n p ℝ := fun k ↦ X k - Xstar
  set Rk : ℕ → Matrix n p ℝ := fun k ↦ (Fk k - F) * Xstar + (Gk k - G)
  have hE_rec : ∀ k : ℕ, E (k + 1) = Fk k * E k + Rk k := fun k ↦ by
    dsimp only [E, Rk]
    rw [hrec k, Matrix.mul_sub, Matrix.sub_mul]
    nth_rw 1 [hfix]
    abel
  have hRk_lim : Tendsto Rk atTop (𝓝 0) := by
    have hFk0 : Tendsto (fun k ↦ Fk k - F) atTop (𝓝 0) := by
      simpa only [sub_self] using hFk.sub_const F
    have h1 : Tendsto (fun k ↦ (Fk k - F) * Xstar) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, Matrix.zero_mul] using
        ((continuous_id.matrix_mul (continuous_const (y := Xstar))).tendsto 0).comp hFk0
    have h2 : Tendsto (fun k ↦ Gk k - G) atTop (𝓝 0) := by
      simpa only [sub_self] using hGk.sub_const G
    simpa only [add_zero] using h1.add h2
  obtain ⟨Y, α, ρ, k₀, hY_pos, hα, hρ_mem, hY_lo, hFk_contract⟩ :=
    exists_perturbed_lyapunov_contraction hF hFk
  -- Columnwise vector norm decay using V(v) := √(v ⬝ᵥ (Y *ᵥ v))
  set r : ℝ := √ρ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hρ_mem.1
  have hr_lt_one : r < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; simpa using hρ_mem.2
  have hY_tri : ∀ u v : n → ℝ,
      √((u + v) ⬝ᵥ (Y *ᵥ (u + v))) ≤ √(u ⬝ᵥ (Y *ᵥ u)) + √(v ⬝ᵥ (Y *ᵥ v)) := by
    intro u v
    set S := CFC.sqrt Y
    have hS : Sᵀ * S = Y := by
      rw [← conjTranspose_eq_transpose_of_trivial,
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self Y hY_pos.posSemidef.nonneg
    have hquad_S : ∀ w : n → ℝ, w ⬝ᵥ (Y *ᵥ w) = ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 := fun w ↦ by
      rw [← hS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (S *ᵥ w))).symm
    have hsqrt_S : ∀ w : n → ℝ, √(w ⬝ᵥ (Y *ᵥ w)) = ‖WithLp.toLp 2 (S *ᵥ w)‖ := fun w ↦ by
      rw [hquad_S w, Real.sqrt_sq (norm_nonneg _)]
    rw [hsqrt_S (u + v), hsqrt_S u, hsqrt_S v, mulVec_add]
    exact norm_add_le (WithLp.toLp 2 (S *ᵥ u)) (WithLp.toLp 2 (S *ᵥ v))
  -- Prove each column j of E converges to 0
  have hcol_lim : ∀ j : p, Tendsto (fun k ↦ fun i : n ↦ E k i j) atTop (𝓝 0) := fun j ↦ by
    set e : ℕ → n → ℝ := fun k i ↦ E k i j
    set g : ℕ → n → ℝ := fun k i ↦ Rk k i j
    have he_rec : ∀ k : ℕ, e (k + 1) = Fk k *ᵥ e k + g k := fun k ↦ by
      ext i
      have h := congrFun (congrFun (hE_rec k) i) j
      simpa [e, g, mulVec, dotProduct, Matrix.mul_apply] using h
    have hg_lim : Tendsto g atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa [g] using ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hRk_lim i)) j)
    set φ : ℕ → ℝ := fun k ↦ √(e k ⬝ᵥ (Y *ᵥ e k))
    set ψ : ℕ → ℝ := fun k ↦ √(g k ⬝ᵥ (Y *ᵥ g k))
    have hψ_lim : Tendsto ψ atTop (𝓝 0) := by
      have hq : Tendsto (fun k ↦ g k ⬝ᵥ (Y *ᵥ g k)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mulVec_zero, dotProduct_zero] using
          ((by fun_prop : Continuous fun w : n → ℝ ↦ w ⬝ᵥ (Y *ᵥ w)).tendsto 0).comp hg_lim
      dsimp only [ψ]
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hq
    have hφ_step : ∀ k ≥ k₀, φ (k + 1) ≤ r * φ k + ψ k := fun k hk ↦ by
      have htri : φ (k + 1) ≤ √((Fk k *ᵥ e k) ⬝ᵥ (Y *ᵥ (Fk k *ᵥ e k))) + ψ k := by
        dsimp only [φ, ψ]
        rw [he_rec k]
        exact hY_tri (Fk k *ᵥ e k) (g k)
      have hcon : (Fk k *ᵥ e k) ⬝ᵥ (Y *ᵥ (Fk k *ᵥ e k)) ≤ ρ * (e k ⬝ᵥ (Y *ᵥ e k)) := by
        have h := posSemidef_quad_nonneg (hFk_contract k hk) (e k)
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          dotProduct_transpose_mul_mul_mulVec, sub_nonneg] at h
        exact h
      have hsqrt_con : √((Fk k *ᵥ e k) ⬝ᵥ (Y *ᵥ (Fk k *ᵥ e k))) ≤ r * φ k := by
        calc √((Fk k *ᵥ e k) ⬝ᵥ (Y *ᵥ (Fk k *ᵥ e k)))
            ≤ √(ρ * (e k ⬝ᵥ (Y *ᵥ e k))) := Real.sqrt_le_sqrt hcon
          _ = r * φ k := Real.sqrt_mul hρ_mem.1.le _
      linarith
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε_pos : 0 < (1 - r) * ε / 2 := by nlinarith
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hψ_lim ((1 - r) * ε / 2) hε_pos
      set N₀ : ℕ := max k₀ N₁
      have hψ_small : ∀ k ≥ N₀, ψ k < (1 - r) * ε / 2 := fun k hk ↦ by
        have h := hN₁ k (le_trans (le_max_right _ _) hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at h
        exact h
      have htail : ∀ m : ℕ, φ (N₀ + m) ≤ r ^ m * φ N₀ + ε / 2 := by
        intro m
        induction m with
        | zero => simp; linarith
        | succ m ih =>
          have h1 := hφ_step (N₀ + m) (le_trans (le_max_left _ _) (Nat.le_add_right N₀ m))
          have h2 := hψ_small (N₀ + m) (Nat.le_add_right N₀ m)
          have h3 : r * φ (N₀ + m) ≤ r * (r ^ m * φ N₀ + ε / 2) :=
            mul_le_mul_of_nonneg_left ih hr_pos.le
          rw [Nat.add_assoc] at h1
          rw [pow_succ']
          nlinarith
      have hpow_lim : Tendsto (fun m : ℕ ↦ r ^ m * φ N₀) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one).mul_const (φ N₀)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow_lim (ε / 2) (by linarith)
      refine ⟨N₀ + M, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hm : M ≤ M + m := Nat.le_add_right M m
      have h1 := htail (M + m)
      have h2 := hM (M + m) hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr_pos.le _)
        (Real.sqrt_nonneg _))] at h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Nat.add_assoc]
      linarith
    have hdot_lim : Tendsto (fun k ↦ e k ⬝ᵥ e k) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun k ↦ (φ k) ^ 2 / α) atTop (𝓝 0) := by
        simpa using (hφ_lim.pow 2).div_const α
      refine squeeze_zero (fun k ↦ star_trivial (e k) ▸ dotProduct_self_star_nonneg (e k))
        (fun k ↦ ?_) hsq_lim
      have hsq : (φ k) ^ 2 = e k ⬝ᵥ (Y *ᵥ e k) :=
        Real.sq_sqrt (posSemidef_quad_nonneg hY_pos.posSemidef (e k))
      rw [hsq, le_div_iff₀ hα, mul_comm]
      exact hY_lo (e k)
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hi_sq : Tendsto (fun k ↦ (e k i) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun a _ ↦ mul_self_nonneg _) (Finset.mem_univ i)) hdot_lim
    have hi_abs : Tendsto (fun k ↦ |e k i|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hi_sq
      rw [Real.sqrt_zero] at h
      exact h.congr fun k ↦ Real.sqrt_sq_eq_abs (e k i)
    simpa [Pi.zero_apply] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hi_abs))
  have hE_lim : Tendsto E atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa using (tendsto_pi_nhds.mp (hcol_lim j)) i
  simpa [E] using hE_lim.add_const Xstar

/-- **Asymptotic convergence of time-varying right linear matrix recursions**: if `F` is Schur
stable, `Fk → F`, `Gk → G`, and `Y (k + 1) = Y k * Fk k + Gk k` for all `k`, then
`Y k → G * (1 - F)⁻¹`. -/
theorem IsSchurStable.tendsto_rightLinearRecursion
    {F : Matrix n n ℝ} (hF : F.IsSchurStable)
    {Fk : ℕ → Matrix n n ℝ} {Gk : ℕ → Matrix p n ℝ} {G : Matrix p n ℝ}
    {Y : ℕ → Matrix p n ℝ}
    (hFk : Tendsto Fk atTop (𝓝 F)) (hGk : Tendsto Gk atTop (𝓝 G))
    (hrec : ∀ k : ℕ, Y (k + 1) = Y k * Fk k + Gk k) :
    Tendsto Y atTop (𝓝 (G * (1 - F)⁻¹)) := by
  have hFkT : Tendsto (fun k ↦ (Fk k)ᵀ) atTop (𝓝 Fᵀ) :=
    (continuous_id.matrix_transpose.tendsto F).comp hFk
  have hGkT : Tendsto (fun k ↦ (Gk k)ᵀ) atTop (𝓝 Gᵀ) :=
    (continuous_id.matrix_transpose.tendsto G).comp hGk
  have hrecT : ∀ k : ℕ, (Y (k + 1))ᵀ = (Fk k)ᵀ * (Y k)ᵀ + (Gk k)ᵀ := fun k ↦ by
    rw [hrec k, transpose_add, transpose_mul]
  have hT := hF.transpose.tendsto_leftLinearRecursion (X := fun k ↦ (Y k)ᵀ) hFkT hGkT hrecT
  have hlim := (continuous_id.matrix_transpose.tendsto ((1 - Fᵀ)⁻¹ * Gᵀ)).comp hT
  have htr_inv : ((1 - Fᵀ)⁻¹ * Gᵀ)ᵀ = G * (1 - F)⁻¹ := by
    have hsub : 1 - Fᵀ = (1 - F)ᵀ := by simp
    rw [transpose_mul, transpose_transpose, hsub, ← transpose_nonsing_inv, transpose_transpose]
  simpa only [Function.comp_def, id_eq, transpose_transpose, htr_inv] using hlim

end SchurNeumannAndRecursions

/-! ### Concrete `Fin 2` witnesses and detectability-sharpness counterexample -/

section FinTwoWitnesses

/-- On `Fin 2`, `Q₁ = 1` and `Q₂ = 2 • 1` satisfy `Q₁ ≤ Q₂` in the Loewner order, and detectability
of `(1, CFC.sqrt 1)` transfers to `(1, CFC.sqrt (2 • 1))` via
`isDetectable_sqrt_of_posSemidef_sub`. -/
theorem isDetectable_sqrt_posSemidef_witness_fin_two :
    IsDetectable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (CFC.sqrt ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hQ₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := PosDef.one.posSemidef
  have hQ₂ : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef
  have hsub : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1).PosSemidef := by
    have heq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 = 1 := by
      rw [show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 =
        (2 - 1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by rw [sub_smul, one_smul]]
      norm_num
    rw [heq]; exact PosDef.one.posSemidef
  have hdet₁ : IsDetectable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine isDetectable_of_posSemidef_sub (C₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_ ?_
    · have hfac : (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
          CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← conjTranspose_eq_transpose_of_trivial,
          (nonneg_iff_posSemidef.mp
            (CFC.sqrt_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ))).isHermitian.eq]
        exact CFC.sqrt_mul_sqrt_self _ hQ₁.nonneg
      rw [hfac, transpose_one, Matrix.one_mul, sub_self]
      exact PosSemidef.zero
    · exact isDetectable_iff.mpr ⟨1, by simpa using (isSchurStable_zero (n := Fin 2))⟩
  exact isDetectable_sqrt_of_posSemidef_sub hQ₁ hQ₂ hsub hdet₁

/-- On `Fin 2`, for `(A, B, Q, R) = (1, 1, 1, 1)` and positive-semidefinite initialization
`P₀ = 2 • 1`, `riccatiIter` converges exponentially in Frobenius norm to the golden-ratio
stabilizing DARE solution `((1 + √5) / 2) • 1`. -/
theorem exists_frobenius_riccatiIter_bound_fin_two :
    ∃ C > 0, ∃ γ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k : ℕ,
        ‖riccatiIter
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((2 : ℝ) • 1) k - (((1 + √5) / 2 : ℝ) • 1)‖ ≤ C * γ ^ k := by
  have hQ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := PosDef.one.posSemidef
  have hstab : IsStabilizable (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    isStabilizable_iff.mpr
      ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ), by rw [Matrix.mul_one, sub_self]; exact isSchurStable_zero⟩
  have hdet : IsDetectable (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine isDetectable_of_posSemidef_sub (C₁ := (1 : Matrix (Fin 2) (Fin 2) ℝ)) ?_ ?_
    · have hfac : (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
          CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← conjTranspose_eq_transpose_of_trivial,
          (nonneg_iff_posSemidef.mp
            (CFC.sqrt_nonneg (1 : Matrix (Fin 2) (Fin 2) ℝ))).isHermitian.eq]
        exact CFC.sqrt_mul_sqrt_self _ hQ.nonneg
      rw [hfac, transpose_one, Matrix.one_mul, sub_self]
      exact PosSemidef.zero
    · exact isDetectable_iff.mpr ⟨1, by simpa using (isSchurStable_zero (n := Fin 2))⟩
  exact exists_frobenius_riccatiIter_bound hQ PosDef.one
    (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).posSemidef hstab hdet
    isStabilizingDARE_goldenRatio_smul_one_fin_two

/-- **Detectability-sharpness counterexample on `Fin 2`**: for `(A, B, Q, R) = (2 • 1, 1, 0, 1)`,
`(A, B)` is stabilizable and `Pstar = 3 • 1` is a stabilizing DARE solution (`Astar = (1/2) • 1`),
yet `(A, CFC.sqrt 0)` is **not** detectable and the zero-initialized Riccati iteration remains
identically `0`, so `riccatiIter (2 • 1) 1 0 1 0` does **not** converge to `Pstar`. -/
theorem exists_isStabilizingDARE_riccatiIter_zero_not_tendsto_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    IsStabilizable A B ∧
      ¬ IsDetectable A (CFC.sqrt Q) ∧
      IsStabilizingDARE A B Q R Pstar ∧
      (∀ k : ℕ, riccatiIter A B Q R 0 k = 0) ∧
      ¬ Tendsto (riccatiIter A B Q R 0) atTop (𝓝 Pstar) := by
  intro A B Q R Pstar
  have hstab : IsStabilizable A B :=
    isStabilizable_iff.mpr ⟨A, by simpa [A, B] using (isSchurStable_zero (n := Fin 2))⟩
  have hsqrt0 : CFC.sqrt Q = 0 := by
    have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
      rw [← conjTranspose_eq_transpose_of_trivial,
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self Q (by simp [Q])
    ext i j
    have hcol : ((CFC.sqrt Q) *ᵥ Pi.single j 1) ⬝ᵥ ((CFC.sqrt Q) *ᵥ Pi.single j 1) = 0 := by
      have hq : (Pi.single j (1 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single j 1) = 0 := by simp [Q]
      rw [← hfac, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at hq
      exact hq
    have hv := dotProduct_self_eq_zero.mp hcol
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hv i
  have hnotdet : ¬ IsDetectable A (CFC.sqrt Q) := by
    rw [hsqrt0, isDetectable_iff]
    rintro ⟨L, hL⟩
    rw [Matrix.mul_zero, sub_zero] at hL
    have h2 : Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) atTop (𝓝 0) := by
      have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (isSchurStable_iff.mp hL) 0)) 0
      simpa using h
    have hge1 : ∀ k : ℕ, (1 : ℝ) ≤ (A ^ k) 0 0 := fun k ↦ by
      have hpow : A ^ k = ((2 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp [A, smul_pow]
      rw [hpow, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      exact one_le_pow₀ (by norm_num)
    have hle := ge_of_tendsto h2 (Eventually.of_forall hge1)
    linarith
  have hS : lqrControlHessian B R Pstar = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [lqrControlHessian_def]
    dsimp only [B, R, Pstar]
    rw [transpose_one, Matrix.one_mul, Matrix.mul_one,
      show (1 : Matrix (Fin 2) (Fin 2) ℝ) + (3 : ℝ) • 1 = (1 + 3 : ℝ) • 1 by
        rw [add_smul, one_smul]]
    norm_num
  have h4ne : (4 : ℝ) ≠ 0 := by norm_num
  let : Invertible (4 : ℝ) := invertibleOfNonzero h4ne
  have hSinv : (lqrControlHessian B R Pstar)⁻¹ = (4⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (4 : ℝ) (by simp), inv_one, invOf_eq_inv]
  have hdare : riccatiStep A B Q R Pstar = Pstar := by
    rw [riccatiStep_def, hSinv]
    dsimp only [A, B, Q, Pstar]
    simp only [zero_add, transpose_smul, transpose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [← sub_smul]
    congr 1; norm_num
  have hgain : lqrGain A B R Pstar = ((3 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [lqrGain_def, hSinv]
    dsimp only [A, B, Pstar]
    simp only [transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    congr 1; norm_num
  have hcl : A - B * lqrGain A B R Pstar = ((1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgain]
    dsimp only [A, B]
    rw [Matrix.one_mul, ← sub_smul]
    congr 1; norm_num
  have hPstar_dare : IsStabilizingDARE A B Q R Pstar := by
    rw [isStabilizingDARE_iff]
    refine ⟨(PosDef.one.smul (by norm_num : (0 : ℝ) < 3)).posSemidef, hdare, ?_⟩
    rw [hcl]
    exact isSchurStable_smul_one (by norm_num)
  have hZ0 : ∀ k : ℕ, riccatiIter A B Q R 0 k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [riccatiIter_succ, ih, riccatiStep_def]
      simp [Q]
  have hnot_tendsto : ¬ Tendsto (riccatiIter A B Q R 0) atTop (𝓝 Pstar) := by
    intro hlim
    have h0 : Tendsto (riccatiIter A B Q R 0) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun k ↦ (hZ0 k).symm
    have heq := tendsto_nhds_unique h0 hlim
    have h00 := congrFun (congrFun heq 0) 0
    simp [Pstar] at h00
  exact ⟨hstab, hnotdet, hPstar_dare, hZ0, hnot_tendsto⟩

end FinTwoWitnesses

end Matrix
