module

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import PaperLib.Optimization.TrustRegion.ConvergenceRate

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Truncated Splitting-Newton Direction Recurrences and Superlinear Convergence

Theory and convergence results for regularized matrix-splitting Newton methods on
finite-dimensional Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Positive-semidefinite regularization contraction (`Matrix`)**: for real matrices
   `M, H : Matrix ι ι ℝ` with `M.PosSemidef` and `H.PosDef`, `M + H` is positive definite and
   invertible, `(M + H)⁻¹ * M` has complex spectral radius `< 1`, and `((M + H)⁻¹ * M) ^ k → 0`.
   A `Fin 2` counterexample shows sharpness when `M` is not positive semidefinite.
2. **Truncated splitting-Newton direction recurrence (`Optimization.splittingNewtonDir`)**:
   `d₀ = (M + H)⁻¹ *ᵥ g`, `d_{j+1} = (M + H)⁻¹ *ᵥ (g + M *ᵥ d_j)`, with closed-form geometric
   series identity `d_t = (1 - ((M + H)⁻¹ * M) ^ (t + 1)) *ᵥ (H⁻¹ *ᵥ g)` whenever `IsUnit (M + H)`
   and `IsUnit H`.
3. **Outer splitting-Newton iteration and Q-superlinear convergence**:
   `Optimization.splittingNewtonStep`, `Optimization.splittingNewtonIter`, stationary fixed points,
   Fréchet derivative at stationary points, `convergesQSuperlinearlyTo_splittingNewtonIter` under
   `α t → 1` (and `α t = 1 - δ ^ (t + 1)` for `δ ∈ [0, 1)`), plus `Fin 2` witnesses.

## Main declarations

- **Positive-semidefinite regularization contraction (`Matrix`)**:
  `Matrix.PosSemidef.add_posDef`, `Matrix.PosSemidef.add_posDef_isUnit`,
  `Matrix.PosSemidef.spectralRadius_inv_add_mul_lt_one`,
  `Matrix.PosSemidef.tendsto_pow_inv_add_mul_nhds_zero`,
  `Matrix.exists_not_posSemidef_inv_add_mul_noncontractive_fin_two`.
- **Truncated splitting-Newton direction recurrence (`Optimization`)**:
  `Optimization.splittingNewtonDir`, `Optimization.splittingNewtonDir_def`,
  `Optimization.splittingNewtonDir_zero`, `Optimization.splittingNewtonDir_succ`,
  `Optimization.splittingNewtonDir_zero_grad`, `Optimization.splittingNewtonDir_zero_reg`,
  `Optimization.splittingNewtonDir_eq_one_sub_pow_mulVec_inv`,
  `Optimization.splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec`.
- **Outer iteration, Fréchet derivative & Q-superlinear convergence (`Optimization`)**:
  `Optimization.splittingNewtonStep`, `Optimization.splittingNewtonStep_def`,
  `Optimization.splittingNewtonStep_zero_step`,
  `Optimization.splittingNewtonStep_fixed_of_grad_zero`,
  `Optimization.splittingNewtonIter`, `Optimization.splittingNewtonIter_def`,
  `Optimization.splittingNewtonIter_zero`, `Optimization.splittingNewtonIter_succ`,
  `Optimization.splittingNewtonIter_fixed_of_grad_zero`,
  `Optimization.hasFDerivAt_splittingNewtonDir_at_stationary`,
  `Optimization.convergesQSuperlinearlyTo_splittingNewtonIter`,
  `Optimization.tendsto_norm_div_splittingNewtonIter`,
  `Optimization.convergesQSuperlinearlyTo_splittingNewtonIter_geomStep`.
- **Positive and sharpness `Fin 2` witnesses (`Optimization`)**:
  `Optimization.exists_splittingNewtonIter_qSuperlinear_fin_two`,
  `Optimization.exists_splittingNewtonIter_not_qSuperlinear_constStep_fin_two`,
  `Optimization.exists_splittingNewtonIter_not_qSuperlinear_geomStep_one_fin_two`.

## References

* Yeming Xu, Qi Liu, Liping Zhang, Huanshui Zhang, Minyue Fu, *A New Perspective on Optimal
  Power Flow: From Control Theory to Numerical Optimization*, arXiv:2610.39613 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology NNReal ENNReal ComplexOrder

/-! ### Positive-semidefinite regularization contraction -/

namespace Matrix

private lemma posDef_map_ofReal {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A.map Complex.ofReal).PosDef := by
  cases nonempty_fintype ι
  have hHerm : (A.map Complex.ofReal).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hA.isHermitian.eq i) j)
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  rw [hA.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal x]
  exact RCLike.pos_iff.mpr ⟨by simpa using hA.complexQuadForm_pos hx, by simp⟩

private lemma tendsto_zero_of_map_ofReal {ι : Type*} {F : ℕ → Matrix ι ι ℝ}
    (hC : Tendsto (fun k : ℕ ↦ (F k).map Complex.ofReal) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcoord : Tendsto (fun k : ℕ ↦ ((F k).map Complex.ofReal) i j) atTop (𝓝 0) :=
    ((continuous_apply_apply i j).tendsto 0).comp hC
  have hre : Tendsto (fun k : ℕ ↦ (((F k).map Complex.ofReal) i j).re) atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp hcoord
  exact hre.congr fun k ↦ by simp

/-- If `M` is positive semidefinite and `H` is positive definite, then `M + H` is positive
definite. -/
theorem PosSemidef.add_posDef {ι : Type*} {M H : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hH : H.PosDef) : (M + H).PosDef :=
  hH.posSemidef_add hM

section PosSemidefRegularization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `M` is positive semidefinite and `H` is positive definite, then `M + H` is a unit. -/
theorem PosSemidef.add_posDef_isUnit {M H : Matrix ι ι ℝ} (hM : M.PosSemidef) (hH : H.PosDef) :
    IsUnit (M + H) :=
  (hM.add_posDef hH).isUnit

/-- **Positive-semidefinite regularization spectral contraction**: for real matrices `M, H` with
`M.PosSemidef` and `H.PosDef`, the splitting iteration matrix `(M + H)⁻¹ * M` has complex spectral
radius strictly less than `1`. -/
theorem PosSemidef.spectralRadius_inv_add_mul_lt_one {M H : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hH : H.PosDef) :
    spectralRadius ℂ (((M + H)⁻¹ * M).map Complex.ofReal) < 1 := by
  have hMH_pd : (M + H).PosDef := hH.posSemidef_add hM
  have hMH_unit : IsUnit (M + H) := hMH_pd.isUnit
  set AC : Matrix ι ι ℂ := H.map Complex.ofReal
  set MC : Matrix ι ι ℂ := (M + H).map Complex.ofReal
  set NC : Matrix ι ι ℂ := M.map Complex.ofReal
  have hAC_pd : AC.PosDef := posDef_map_ofReal hH
  have hsplit_real : H.IsMatrixSplitting (M + H) M :=
    isMatrixSplitting_iff.mpr ⟨hMH_unit, by abel⟩
  have hsplit_C : AC.IsMatrixSplitting MC NC := isMatrixSplitting_map_ofReal hsplit_real
  have h2MH_pd : ((2 : ℝ) • M + H).PosDef :=
    hH.posSemidef_add (hM.smul (by norm_num : (0 : ℝ) ≤ 2))
  have hsum_eq : MCᴴ + NC = ((2 : ℝ) • M + H).map Complex.ofReal := by
    have hMH_symm : (M + H)ᵀ = M + H := hMH_pd.isHermitian.isSymm.eq
    ext i j
    change star ((M + H) j i : ℂ) + (M i j : ℂ) = (((2 : ℝ) * M i j + H i j : ℝ) : ℂ)
    have hij : (M + H) j i = M i j + H i j :=
      (congrFun (congrFun hMH_symm i) j).trans rfl
    rw [hij, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hP : AC.IsPRegularSplitting MC NC :=
    isPRegularSplitting_iff.mpr ⟨hsplit_C, hsum_eq ▸ posDef_map_ofReal h2MH_pd⟩
  have hlt := (hAC_pd.isHermitian.posDef_iff_spectralRadius_splittingIterMatrix_lt_one hP).mp hAC_pd
  rwa [splittingIterMatrix_map_ofReal hMH_unit, splittingIterMatrix_def] at hlt

/-- **Power convergence of positive-semidefinite regularization**: for real matrices `M, H` with
`M.PosSemidef` and `H.PosDef`, the matrix powers `((M + H)⁻¹ * M) ^ k` tend to `0` as `k → ∞`. -/
theorem PosSemidef.tendsto_pow_inv_add_mul_nhds_zero {M H : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hH : H.PosDef) :
    Tendsto (fun k : ℕ ↦ ((M + H)⁻¹ * M) ^ k) atTop (𝓝 0) := by
  set G : Matrix ι ι ℝ := (M + H)⁻¹ * M
  have hC : Tendsto (fun k : ℕ ↦ (G.map Complex.ofReal) ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one _).mpr
      (hM.spectralRadius_inv_add_mul_lt_one hH)
  exact tendsto_zero_of_map_ofReal (hC.congr fun k ↦ (Matrix.map_pow G Complex.ofRealHom k).symm)

/-- **Hypothesis-sharpness counterexample on `Fin 2`**: dropping `M.PosSemidef` breaks spectral
contraction even when `H = 1` is positive definite and `M + H` is invertible. With
`M = diagonal ![-2, 0]`, `(M + H)⁻¹ * M = diagonal ![2, 0]` has spectral radius `≥ 1` and its
powers do not converge to `0`. -/
theorem exists_not_posSemidef_inv_add_mul_noncontractive_fin_two :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 0]
    H.PosDef ∧ ¬ M.PosSemidef ∧ IsUnit (M + H) ∧
      (M + H)⁻¹ * M = diagonal ![2, 0] ∧
      ¬ spectralRadius ℂ (((M + H)⁻¹ * M).map Complex.ofReal) < 1 ∧
      ¬ Tendsto (fun k : ℕ ↦ ((M + H)⁻¹ * M) ^ k) atTop (𝓝 0) := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 0]
  have hnotM : ¬ M.PosSemidef := fun hM ↦ by
    have h0 := hM.dotProduct_mulVec_nonneg ![1, 0]
    simp [M, dotProduct, mulVec, Fin.sum_univ_two] at h0
    linarith
  have hMH_eq : M + H = diagonal ![-1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, H]; norm_num
  have hMH_sq : (M + H) * (M + H) = 1 := by
    rw [hMH_eq, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hG : (M + H)⁻¹ * M = diagonal ![2, 0] := by
    rw [Matrix.inv_eq_right_inv hMH_sq, hMH_eq, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnot_rho : ¬ spectralRadius ℂ (((M + H)⁻¹ * M).map Complex.ofReal) < 1 := by
    rw [hG, spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
    push Not
    refine ⟨(2 : ℂ), ![1, 0], fun h0 ↦ by simpa using congrFun h0 0, ?_, by norm_num⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hnot_tendsto : ¬ Tendsto (fun k : ℕ ↦ ((M + H)⁻¹ * M) ^ k) atTop (𝓝 0) := fun hlim ↦ by
    have h00 : Tendsto (fun k : ℕ ↦ (((M + H)⁻¹ * M) ^ k) 0 0) atTop (𝓝 0) :=
      ((continuous_apply (0 : Fin 2)).tendsto 0).comp
        (((continuous_apply (0 : Fin 2)).tendsto 0).comp hlim)
    have hval : (fun k : ℕ ↦ (((M + H)⁻¹ * M) ^ k) 0 0) = fun k ↦ (2 : ℝ) ^ k := by
      funext k; rw [hG, diagonal_pow, diagonal_apply_eq]; simp
    rw [hval] at h00
    obtain ⟨k, hk⟩ := (h00.eventually (Iio_mem_nhds zero_lt_one)).exists
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  exact ⟨PosDef.one, hnotM, isUnit_iff_exists_inv.mpr ⟨M + H, hMH_sq⟩, hG, hnot_rho, hnot_tendsto⟩

end PosSemidefRegularization

end Matrix

/-! ### Truncated Splitting-Newton Direction Recurrence and Outer Iteration -/

namespace Optimization

section DirectionRecurrence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated splitting-Newton inner direction recurrence for regularization matrix `M`, Hessian
`H`, and gradient `g`:
- `splittingNewtonDir M H g 0 = (M + H)⁻¹ *ᵥ g`
- `splittingNewtonDir M H g (j + 1) = (M + H)⁻¹ *ᵥ (g + M *ᵥ splittingNewtonDir M H g j)`. -/
noncomputable def splittingNewtonDir (M H : Matrix ι ι ℝ) (g : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => (M + H)⁻¹ *ᵥ g
  | j + 1 => (M + H)⁻¹ *ᵥ (g + M *ᵥ splittingNewtonDir M H g j)

/-- Definitional recursion characterization of `Optimization.splittingNewtonDir`. -/
theorem splittingNewtonDir_def (M H : Matrix ι ι ℝ) (g : ι → ℝ) (t : ℕ) :
    splittingNewtonDir M H g t =
      match t with
      | 0 => (M + H)⁻¹ *ᵥ g
      | j + 1 => (M + H)⁻¹ *ᵥ (g + M *ᵥ splittingNewtonDir M H g j) := by
  cases t <;> rfl

/-- Base case `t = 0` of `Optimization.splittingNewtonDir`. -/
@[simp, grind =]
theorem splittingNewtonDir_zero (M H : Matrix ι ι ℝ) (g : ι → ℝ) :
    splittingNewtonDir M H g 0 = (M + H)⁻¹ *ᵥ g := rfl

/-- Inductive step `t + 1` of `Optimization.splittingNewtonDir`. -/
@[simp, grind =]
theorem splittingNewtonDir_succ (M H : Matrix ι ι ℝ) (g : ι → ℝ) (t : ℕ) :
    splittingNewtonDir M H g (t + 1) =
      (M + H)⁻¹ *ᵥ (g + M *ᵥ splittingNewtonDir M H g t) := rfl

/-- At zero gradient `g = 0`, `Optimization.splittingNewtonDir` vanishes identically. -/
@[simp]
theorem splittingNewtonDir_zero_grad (M H : Matrix ι ι ℝ) (t : ℕ) :
    splittingNewtonDir M H 0 t = 0 := by
  induction t with
  | zero => simp
  | succ t ih => simp [ih]

/-- With zero regularization `M = 0`, `Optimization.splittingNewtonDir` returns the exact Newton
direction `H⁻¹ *ᵥ g` for every `t : ℕ`. -/
@[simp]
theorem splittingNewtonDir_zero_reg (H : Matrix ι ι ℝ) (g : ι → ℝ) (t : ℕ) :
    splittingNewtonDir 0 H g t = H⁻¹ *ᵥ g := by
  cases t <;> simp

/-- **Exact closed-form geometric series identity** for `Optimization.splittingNewtonDir`:
whenever `M + H` and `H` are invertible,
`splittingNewtonDir M H g t = (1 - ((M + H)⁻¹ * M) ^ (t + 1)) *ᵥ (H⁻¹ *ᵥ g)`. -/
theorem splittingNewtonDir_eq_one_sub_pow_mulVec_inv {M H : Matrix ι ι ℝ}
    (hMH : IsUnit (M + H)) (hH : IsUnit H) (g : ι → ℝ) (t : ℕ) :
    splittingNewtonDir M H g t = (1 - ((M + H)⁻¹ * M) ^ (t + 1)) *ᵥ (H⁻¹ *ᵥ g) := by
  set G : Matrix ι ι ℝ := (M + H)⁻¹ * M
  have hdetMH : IsUnit (M + H).det := (M + H).isUnit_iff_isUnit_det.mp hMH
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have hsplit : 1 - G = (M + H)⁻¹ * H := by
    calc
      1 - G = (M + H)⁻¹ * (M + H) - (M + H)⁻¹ * M := by
        rw [nonsing_inv_mul (M + H) hdetMH]
      _ = (M + H)⁻¹ * ((M + H) - M) := (Matrix.mul_sub _ _ _).symm
      _ = (M + H)⁻¹ * H := by rw [add_sub_cancel_left]
  have hg : (M + H)⁻¹ *ᵥ g = (1 - G) *ᵥ (H⁻¹ *ᵥ g) := by
    rw [mulVec_mulVec, hsplit, Matrix.mul_assoc, mul_nonsing_inv H hdetH, Matrix.mul_one]
  induction t with
  | zero => simpa [pow_one, G] using hg
  | succ t ih =>
    rw [splittingNewtonDir_succ, mulVec_add, mulVec_mulVec, ih, hg,
      show ((M + H)⁻¹ * M) *ᵥ ((1 - G ^ (t + 1)) *ᵥ (H⁻¹ *ᵥ g)) =
        (G * (1 - G ^ (t + 1))) *ᵥ (H⁻¹ *ᵥ g) from mulVec_mulVec _ _ _,
      ← add_mulVec]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_one, ← pow_succ' G (t + 1)]
    abel

/-- Matrix-product form of `Optimization.splittingNewtonDir_eq_one_sub_pow_mulVec_inv`:
`splittingNewtonDir M H g t = ((1 - ((M + H)⁻¹ * M) ^ (t + 1)) * H⁻¹) *ᵥ g`. -/
theorem splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec {M H : Matrix ι ι ℝ}
    (hMH : IsUnit (M + H)) (hH : IsUnit H) (g : ι → ℝ) (t : ℕ) :
    splittingNewtonDir M H g t = ((1 - ((M + H)⁻¹ * M) ^ (t + 1)) * H⁻¹) *ᵥ g := by
  rw [splittingNewtonDir_eq_one_sub_pow_mulVec_inv hMH hH g t, mulVec_mulVec]

end DirectionRecurrence

section OuterIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One outer splitting-Newton step on `EuclideanSpace ℝ ι` with regularization `M`, gradient map
`gradF`, Hessian map `hessF`, step size `α`, and inner truncation index `t`. -/
noncomputable def splittingNewtonStep (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℝ) (t : ℕ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  u - α • WithLp.toLp 2 (splittingNewtonDir M (hessF u) (WithLp.ofLp (gradF u)) t)

/-- Definitional unfolding of `Optimization.splittingNewtonStep`. -/
theorem splittingNewtonStep_def (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℝ) (t : ℕ)
    (u : EuclideanSpace ℝ ι) :
    splittingNewtonStep M gradF hessF α t u =
      u - α • WithLp.toLp 2 (splittingNewtonDir M (hessF u) (WithLp.ofLp (gradF u)) t) := rfl

/-- With step size `α = 0`, `Optimization.splittingNewtonStep` leaves `u` unchanged. -/
@[simp, grind =]
theorem splittingNewtonStep_zero_step (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (t : ℕ) (u : EuclideanSpace ℝ ι) :
    splittingNewtonStep M gradF hessF 0 t u = u := by
  simp [splittingNewtonStep_def]

/-- Any stationary point (`gradF uStar = 0`) is a fixed point of `Optimization.splittingNewtonStep`.
-/
theorem splittingNewtonStep_fixed_of_grad_zero (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℝ) (t : ℕ) {uStar : EuclideanSpace ℝ ι}
    (hgrad : gradF uStar = 0) :
    splittingNewtonStep M gradF hessF α t uStar = uStar := by
  simp [splittingNewtonStep_def, hgrad]

/-- Outer truncated splitting-Newton iteration initialized at `u₀ : EuclideanSpace ℝ ι` with
step-size schedule `α : ℕ → ℝ` and inner truncation count `t` at outer step `t`:
- `splittingNewtonIter M gradF hessF α u₀ 0 = u₀`
- `splittingNewtonIter M gradF hessF α u₀ (t + 1) =
    splittingNewtonStep M gradF hessF (α t) t (splittingNewtonIter M gradF hessF α u₀ t)`. -/
noncomputable def splittingNewtonIter (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℕ → ℝ) (u₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι
  | 0 => u₀
  | t + 1 => splittingNewtonStep M gradF hessF (α t) t (splittingNewtonIter M gradF hessF α u₀ t)

/-- Definitional recursion characterization of `Optimization.splittingNewtonIter`. -/
theorem splittingNewtonIter_def (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℕ → ℝ) (u₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    splittingNewtonIter M gradF hessF α u₀ t =
      match t with
      | 0 => u₀
      | k + 1 =>
        splittingNewtonStep M gradF hessF (α k) k (splittingNewtonIter M gradF hessF α u₀ k) := by
  cases t <;> rfl

/-- Initial iterate `t = 0` of `Optimization.splittingNewtonIter`. -/
@[simp, grind =]
theorem splittingNewtonIter_zero (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℕ → ℝ) (u₀ : EuclideanSpace ℝ ι) :
    splittingNewtonIter M gradF hessF α u₀ 0 = u₀ := rfl

/-- Inductive step `t + 1` of `Optimization.splittingNewtonIter`. -/
@[simp, grind =]
theorem splittingNewtonIter_succ (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℕ → ℝ) (u₀ : EuclideanSpace ℝ ι) (t : ℕ) :
    splittingNewtonIter M gradF hessF α u₀ (t + 1) =
      splittingNewtonStep M gradF hessF (α t) t (splittingNewtonIter M gradF hessF α u₀ t) := rfl

/-- Starting `Optimization.splittingNewtonIter` at a stationary point (`gradF uStar = 0`) remains
constant at `uStar`. -/
theorem splittingNewtonIter_fixed_of_grad_zero (M : Matrix ι ι ℝ)
    (gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (α : ℕ → ℝ) {uStar : EuclideanSpace ℝ ι}
    (hgrad : gradF uStar = 0) (t : ℕ) :
    splittingNewtonIter M gradF hessF α uStar t = uStar := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [splittingNewtonIter_succ, ih,
      splittingNewtonStep_fixed_of_grad_zero _ _ _ _ _ hgrad]

/-! ### Private continuity and operator-norm helpers -/

private noncomputable abbrev toEuclideanCLMHom :
    Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
  (LinearMap.toContinuousLinearMap :
    (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ≃ₗ[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toLinearMap.comp
    (Matrix.toEuclideanLin :
      Matrix ι ι ℝ ≃ₗ[ℝ] (EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)).toLinearMap

private lemma continuous_toEuclideanCLM :
    Continuous (fun A : Matrix ι ι ℝ ↦ A.toEuclideanLin.toContinuousLinearMap) :=
  toEuclideanCLMHom.continuous_of_finiteDimensional.congr fun _ ↦ rfl

private lemma continuousAt_matrix_inv_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    ContinuousAt Inv.inv A := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hinv_cont : ContinuousAt (Ring.inverse : ℝ → ℝ) A.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet_ne
  exact continuousAt_matrix_inv A hinv_cont

private lemma toEuclideanCLM_apply (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin.toContinuousLinearMap v = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl

private lemma toEuclideanCLM_mul (A B : Matrix ι ι ℝ) :
    (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
  ext v i; simp [toEuclideanCLM_apply, mulVec_mulVec]

private lemma toEuclideanCLM_one :
    (1 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
  ext v i; simp

private lemma toEuclideanCLM_sub (A B : Matrix ι ι ℝ) :
    (A - B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap - B.toEuclideanLin.toContinuousLinearMap :=
  map_sub toEuclideanCLMHom A B

private lemma toEuclideanCLM_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    (c • A).toEuclideanLin.toContinuousLinearMap =
      c • A.toEuclideanLin.toContinuousLinearMap :=
  map_smul toEuclideanCLMHom c A

private lemma eventually_isUnit_of_tendsto {X : Type*} {l : Filter X}
    {f : X → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} (hf : Tendsto f l (𝓝 A)) (hA : IsUnit A) :
    ∀ᶠ x in l, IsUnit (f x) := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp (A.isUnit_iff_isUnit_det.mp hA)
  have hdet_lim : Tendsto (fun x ↦ (f x).det) l (𝓝 A.det) :=
    (continuous_id.matrix_det.tendsto A).comp hf
  exact (hdet_lim.eventually_ne hdet_ne).mono fun x hx ↦
    (f x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hx)

/-- **Fréchet derivative of the truncated splitting-Newton direction at a stationary point**:
if `gradF uStar = 0`, `gradF` has Fréchet derivative `hessF uStar` at `uStar`, `hessF` is
continuous at `uStar`, and both `M + hessF uStar` and `hessF uStar` are invertible, then the map
`u ↦ WithLp.toLp 2 (splittingNewtonDir M (hessF u) (WithLp.ofLp (gradF u)) t)` has Fréchet
derivative `(1 - ((M + hessF uStar)⁻¹ * M) ^ (t + 1)).toEuclideanLin.toContinuousLinearMap` at
`uStar`. -/
theorem hasFDerivAt_splittingNewtonDir_at_stationary (M : Matrix ι ι ℝ)
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {uStar : EuclideanSpace ℝ ι} (t : ℕ)
    (hgrad : gradF uStar = 0)
    (hMH : IsUnit (M + hessF uStar)) (hH : IsUnit (hessF uStar))
    (hderiv : HasFDerivAt gradF (hessF uStar).toEuclideanLin.toContinuousLinearMap uStar)
    (hcont : ContinuousAt hessF uStar) :
    HasFDerivAt
      (fun u ↦ WithLp.toLp 2 (splittingNewtonDir M (hessF u) (WithLp.ofLp (gradF u)) t))
      (1 - ((M + hessF uStar)⁻¹ * M) ^ (t + 1)).toEuclideanLin.toContinuousLinearMap
      uStar := by
  set Hstar : Matrix ι ι ℝ := hessF uStar
  set A : EuclideanSpace ℝ ι → Matrix ι ι ℝ :=
    fun u ↦ (1 - ((M + hessF u)⁻¹ * M) ^ (t + 1)) * (hessF u)⁻¹
  set Astar : Matrix ι ι ℝ := (1 - ((M + Hstar)⁻¹ * M) ^ (t + 1)) * Hstar⁻¹
  have hMH_cont : ContinuousAt (fun u ↦ M + hessF u) uStar := continuousAt_const.add hcont
  have hinvMH_cont : ContinuousAt (fun u ↦ (M + hessF u)⁻¹) uStar :=
    ContinuousAt.comp (f := fun u ↦ M + hessF u) (continuousAt_matrix_inv_of_isUnit hMH) hMH_cont
  have hinvH_cont : ContinuousAt (fun u ↦ (hessF u)⁻¹) uStar :=
    ContinuousAt.comp (f := hessF) (continuousAt_matrix_inv_of_isUnit hH) hcont
  have hA_cont : ContinuousAt A uStar :=
    (continuousAt_const.sub ((hinvMH_cont.mul continuousAt_const).pow (t + 1))).mul hinvH_cont
  have hACLM_cont : ContinuousAt (fun u ↦ (A u).toEuclideanLin.toContinuousLinearMap) uStar :=
    ContinuousAt.comp (f := A) continuous_toEuclideanCLM.continuousAt hA_cont
  have hprod : Astar * Hstar = 1 - ((M + Hstar)⁻¹ * M) ^ (t + 1) := by
    rw [show Astar = (1 - ((M + Hstar)⁻¹ * M) ^ (t + 1)) * Hstar⁻¹ from rfl,
      Matrix.mul_assoc, nonsing_inv_mul Hstar (Hstar.isUnit_iff_isUnit_det.mp hH), Matrix.mul_one]
  have h_ev_eq : (fun u ↦ WithLp.toLp 2 (splittingNewtonDir M (hessF u) (WithLp.ofLp (gradF u)) t))
      =ᶠ[𝓝 uStar] fun u ↦ (A u).toEuclideanLin.toContinuousLinearMap (gradF u) := by
    filter_upwards [eventually_isUnit_of_tendsto hMH_cont hMH,
      eventually_isUnit_of_tendsto hcont hH] with u huMH huH
    rw [toEuclideanCLM_apply]
    congr 1
    exact splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec huMH huH _ t
  suffices hA_fderiv :
      HasFDerivAt (fun u ↦ (A u).toEuclideanLin.toContinuousLinearMap (gradF u))
        (1 - ((M + Hstar)⁻¹ * M) ^ (t + 1)).toEuclideanLin.toContinuousLinearMap uStar by
    exact hA_fderiv.congr_of_eventuallyEq h_ev_eq
  rw [hasFDerivAt_iff_isLittleO]
  have hL_eq : (1 - ((M + Hstar)⁻¹ * M) ^ (t + 1)).toEuclideanLin.toContinuousLinearMap =
      Astar.toEuclideanLin.toContinuousLinearMap.comp
        Hstar.toEuclideanLin.toContinuousLinearMap := by
    rw [← toEuclideanCLM_mul, hprod]
  have hgrad_o : (fun u ↦ gradF u - Hstar.toEuclideanLin.toContinuousLinearMap (u - uStar))
      =o[𝓝 uStar] fun u ↦ u - uStar := by
    simpa [hgrad] using hderiv.isLittleO
  have h_o1 : (fun u ↦ Astar.toEuclideanLin.toContinuousLinearMap
        (gradF u - Hstar.toEuclideanLin.toContinuousLinearMap (u - uStar)))
      =o[𝓝 uStar] fun u ↦ u - uStar :=
    (Astar.toEuclideanLin.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO hgrad_o
  have h_o2 : (fun u ↦ ((A u).toEuclideanLin.toContinuousLinearMap -
        Astar.toEuclideanLin.toContinuousLinearMap) (gradF u))
      =o[𝓝 uStar] fun u ↦ u - uStar := by
    have hdiff_zero : Tendsto (fun u ↦ (A u).toEuclideanLin.toContinuousLinearMap -
        Astar.toEuclideanLin.toContinuousLinearMap) (𝓝 uStar) (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr hACLM_cont
    have hgrad_O : gradF =O[𝓝 uStar] fun u ↦ u - uStar := by
      simpa [hgrad] using hderiv.isBigO_sub
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨C, hC_pos, hC_with⟩ := hgrad_O.exists_pos
    have hsmall : ∀ᶠ u in 𝓝 uStar,
        ‖(A u).toEuclideanLin.toContinuousLinearMap -
          Astar.toEuclideanLin.toContinuousLinearMap‖ ≤ c / C := by
      have hnorm_lim := tendsto_zero_iff_norm_tendsto_zero.mp hdiff_zero
      exact (hnorm_lim.eventually (Iio_mem_nhds (div_pos hc hC_pos))).mono fun _ hu ↦ hu.le
    filter_upwards [hC_with.bound, hsmall] with u huC huS
    calc
      ‖((A u).toEuclideanLin.toContinuousLinearMap -
          Astar.toEuclideanLin.toContinuousLinearMap) (gradF u)‖
          ≤ ‖(A u).toEuclideanLin.toContinuousLinearMap -
              Astar.toEuclideanLin.toContinuousLinearMap‖ * ‖gradF u‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / C) * (C * ‖u - uStar‖) :=
        mul_le_mul huS huC (norm_nonneg _) (div_pos hc hC_pos).le
      _ = c * ‖u - uStar‖ := by field_simp [hC_pos.ne']
  refine (h_o2.add h_o1).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [hgrad, map_zero, sub_zero, hL_eq]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

/-! ### Uniform-in-`t` decay of perturbed powers and Q-superlinear convergence -/

private lemma tendsto_pow_succ_of_tendsto_spectralRadius_lt_one {G : ℕ → Matrix ι ι ℝ}
    {Gstar : Matrix ι ι ℝ} (hlim : Tendsto G atTop (𝓝 Gstar))
    (hrho : spectralRadius ℂ (Gstar.map Complex.ofReal) < 1) :
    Tendsto (fun t : ℕ ↦ (G t) ^ (t + 1)) atTop (𝓝 0) := by
  open scoped Matrix.Norms.L2Operator in
  have hS_exists : ∃ S : Matrix ι ι ℂ, IsUnit S ∧ ‖S * Gstar.map Complex.ofReal * S⁻¹‖ < 1 := by
    have hpow := (tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one
      (Gstar.map Complex.ofReal)).mpr hrho
    exact (tendsto_pow_atTop_nhds_zero_iff_exists_isUnit_l2_opNorm_conj_lt_one _).mp hpow
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨S, hS_unit, hq_lt⟩ := hS_exists
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  set q : ℝ := (‖S * Gstar.map Complex.ofReal * S⁻¹‖ + 1) / 2
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hq_gt : ‖S * Gstar.map Complex.ofReal * S⁻¹‖ < q := by dsimp only [q]; linarith
  have hGC_lim : Tendsto (fun t ↦ (G t).map Complex.ofReal) atTop (𝓝 (Gstar.map Complex.ofReal)) :=
    ((continuous_id.matrix_map Complex.continuous_ofReal).tendsto Gstar).comp hlim
  have hconj_lim : Tendsto (fun t ↦ S * (G t).map Complex.ofReal * S⁻¹) atTop
      (𝓝 (S * Gstar.map Complex.ofReal * S⁻¹)) :=
    (tendsto_const_nhds.mul hGC_lim).mul tendsto_const_nhds
  have hnorm_ev : ∀ᶠ t in atTop, ‖S * (G t).map Complex.ofReal * S⁻¹‖ ≤ q :=
    (((continuous_norm.tendsto _).comp hconj_lim).eventually (Iio_mem_nhds hq_gt)).mono
      fun _ ht ↦ ht.le
  have hpow_C : Tendsto (fun t : ℕ ↦ ((G t).map Complex.ofReal) ^ (t + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : ∀ᶠ t in atTop,
        ‖((G t).map Complex.ofReal) ^ (t + 1)‖ ≤ (‖S⁻¹‖ * ‖S‖) * q ^ (t + 1) := by
      filter_upwards [hnorm_ev] with t ht
      set B : Matrix ι ι ℂ := S * (G t).map Complex.ofReal * S⁻¹
      have hB_pow : ∀ m : ℕ, B ^ m = S * ((G t).map Complex.ofReal) ^ m * S⁻¹ := fun m ↦ by
        induction m with
        | zero => simp [mul_nonsing_inv S hdetS]
        | succ m ih =>
          rw [pow_succ, ih, pow_succ,
            show (S * ((G t).map Complex.ofReal) ^ m * S⁻¹) * (S * (G t).map Complex.ofReal * S⁻¹) =
              S * ((G t).map Complex.ofReal) ^ m * (S⁻¹ * S) * (G t).map Complex.ofReal * S⁻¹ by
                simp only [Matrix.mul_assoc],
            nonsing_inv_mul S hdetS, Matrix.mul_one,
            Matrix.mul_assoc S (((G t).map Complex.ofReal) ^ m)]
      have hpow_conj : ((G t).map Complex.ofReal) ^ (t + 1) = S⁻¹ * B ^ (t + 1) * S := by
        rw [hB_pow (t + 1)]
        exact (show ((G t).map Complex.ofReal) ^ (t + 1) =
            (S⁻¹ * S) * ((G t).map Complex.ofReal) ^ (t + 1) * (S⁻¹ * S) by
          rw [nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]).trans
            (by simp only [Matrix.mul_assoc])
      rw [hpow_conj]
      have h1 : ‖S⁻¹ * B ^ (t + 1) * S‖ ≤ (‖S⁻¹‖ * ‖B ^ (t + 1)‖) * ‖S‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have h2 : ‖B ^ (t + 1)‖ ≤ q ^ (t + 1) :=
        (norm_pow_le' B (Nat.succ_pos t)).trans (pow_le_pow_left₀ (norm_nonneg B) ht (t + 1))
      calc
        ‖S⁻¹ * B ^ (t + 1) * S‖ ≤ (‖S⁻¹‖ * ‖B ^ (t + 1)‖) * ‖S‖ := h1
        _ ≤ (‖S⁻¹‖ * q ^ (t + 1)) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (norm_nonneg _)
        _ = (‖S⁻¹‖ * ‖S‖) * q ^ (t + 1) := by ring
    have hrhs : Tendsto (fun t : ℕ ↦ (‖S⁻¹‖ * ‖S‖) * q ^ (t + 1)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).const_mul (‖S⁻¹‖ * ‖S‖)
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hupper hrhs
  exact Matrix.tendsto_zero_of_map_ofReal
    (hpow_C.congr fun t ↦ (Matrix.map_pow (G t) Complex.ofRealHom (t + 1)).symm)

/-- **Q-superlinear convergence of the truncated splitting-Newton iteration**:
assume `uStar` is a stationary point (`gradF uStar = 0`) where `hessF uStar` is positive definite,
`M` is positive semidefinite, `gradF` has Fréchet derivative `hessF uStar` at `uStar`, `hessF` is
continuous at `uStar`, the iterates `u t = splittingNewtonIter M gradF hessF α u₀ t` converge to
`uStar`, and the step sizes satisfy `α t → 1`. Then `u` converges Q-superlinearly to `uStar`. -/
theorem convergesQSuperlinearlyTo_splittingNewtonIter (M : Matrix ι ι ℝ)
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {α : ℕ → ℝ}
    {u₀ uStar : EuclideanSpace ℝ ι}
    (hgrad : gradF uStar = 0)
    (hHstar : (hessF uStar).PosDef)
    (hM : M.PosSemidef)
    (hderiv : HasFDerivAt gradF (hessF uStar).toEuclideanLin.toContinuousLinearMap uStar)
    (hcont : ContinuousAt hessF uStar)
    (hconv : Tendsto (splittingNewtonIter M gradF hessF α u₀) atTop (𝓝 uStar))
    (hα : Tendsto α atTop (𝓝 1)) :
    ConvergesQSuperlinearlyTo (splittingNewtonIter M gradF hessF α u₀) uStar := by
  set u : ℕ → EuclideanSpace ℝ ι := splittingNewtonIter M gradF hessF α u₀
  set Hstar : Matrix ι ι ℝ := hessF uStar
  have hH_unit : IsUnit Hstar := hHstar.isUnit
  have hMH_unit : IsUnit (M + Hstar) := hM.add_posDef_isUnit hHstar
  have hH_lim : Tendsto (fun t ↦ hessF (u t)) atTop (𝓝 Hstar) := hcont.tendsto.comp hconv
  have hMH_lim : Tendsto (fun t ↦ M + hessF (u t)) atTop (𝓝 (M + Hstar)) :=
    tendsto_const_nhds.add hH_lim
  have h_ev_H : ∀ᶠ t in atTop, IsUnit (hessF (u t)) := eventually_isUnit_of_tendsto hH_lim hH_unit
  have h_ev_MH : ∀ᶠ t in atTop, IsUnit (M + hessF (u t)) :=
    eventually_isUnit_of_tendsto hMH_lim hMH_unit
  have hinvH_lim : Tendsto (fun t ↦ (hessF (u t))⁻¹) atTop (𝓝 Hstar⁻¹) :=
    (continuousAt_matrix_inv_of_isUnit hH_unit).tendsto.comp hH_lim
  have hinvMH_lim : Tendsto (fun t ↦ (M + hessF (u t))⁻¹) atTop (𝓝 (M + Hstar)⁻¹) :=
    (continuousAt_matrix_inv_of_isUnit hMH_unit).tendsto.comp hMH_lim
  set G : ℕ → Matrix ι ι ℝ := fun t ↦ (M + hessF (u t))⁻¹ * M
  set Gstar : Matrix ι ι ℝ := (M + Hstar)⁻¹ * M
  have hGpow_lim : Tendsto (fun t : ℕ ↦ (G t) ^ (t + 1)) atTop (𝓝 0) :=
    tendsto_pow_succ_of_tendsto_spectralRadius_lt_one (hinvMH_lim.mul tendsto_const_nhds)
      (hM.spectralRadius_inv_add_mul_lt_one hHstar)
  set A : ℕ → Matrix ι ι ℝ := fun t ↦ (1 - (G t) ^ (t + 1)) * (hessF (u t))⁻¹
  have hA_lim : Tendsto A atTop (𝓝 Hstar⁻¹) := by
    have h1 : Tendsto (fun t ↦ (1 : Matrix ι ι ℝ) - (G t) ^ (t + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hGpow_lim
    simpa using h1.mul hinvH_lim
  set B : ℕ → Matrix ι ι ℝ := fun t ↦ 1 - α t • (A t * Hstar)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hAH_lim : Tendsto (fun t ↦ A t * Hstar) atTop (𝓝 1) := by
      have hraw := hA_lim.mul (tendsto_const_nhds (x := Hstar))
      rwa [nonsing_inv_mul Hstar (Hstar.isUnit_iff_isUnit_det.mp hH_unit)] at hraw
    have hαAH : Tendsto (fun t ↦ α t • (A t * Hstar)) atTop (𝓝 1) := by
      simpa using hα.smul hAH_lim
    simpa using (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ))).sub hαAH
  set C : ℕ → Matrix ι ι ℝ := fun t ↦ α t • A t
  have hC_lim : Tendsto C atTop (𝓝 Hstar⁻¹) := by simpa using hα.smul hA_lim
  have hBCLM_norm : Tendsto (fun t ↦ ‖(B t).toEuclideanLin.toContinuousLinearMap‖) atTop (𝓝 0) := by
    have hzero : ‖(0 : Matrix ι ι ℝ).toEuclideanLin.toContinuousLinearMap‖ = 0 := by simp
    exact hzero ▸
      (continuous_norm.tendsto _).comp ((continuous_toEuclideanCLM.tendsto 0).comp hB_lim)
  have hCCLM_norm : Tendsto (fun t ↦ ‖(C t).toEuclideanLin.toContinuousLinearMap‖) atTop
      (𝓝 ‖Hstar⁻¹.toEuclideanLin.toContinuousLinearMap‖) :=
    (continuous_norm.tendsto _).comp ((continuous_toEuclideanCLM.tendsto Hstar⁻¹).comp hC_lim)
  set rem : ℕ → EuclideanSpace ℝ ι :=
    fun t ↦ gradF (u t) - Hstar.toEuclideanLin.toContinuousLinearMap (u t - uStar)
  have hrem_ratio : Tendsto (fun t ↦ ‖rem t‖ / ‖u t - uStar‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_o : (fun x ↦ gradF x - Hstar.toEuclideanLin.toContinuousLinearMap (x - uStar))
        =o[𝓝 uStar] fun x ↦ x - uStar := by simpa [hgrad] using hderiv.isLittleO
    rw [Asymptotics.isLittleO_iff] at h_o
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv.eventually (h_o (half_pos hε)))
    refine ⟨N, fun t ht ↦ ?_⟩
    have hnn : 0 ≤ ‖rem t‖ / ‖u t - uStar‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle : ‖rem t‖ / ‖u t - uStar‖ ≤ ε / 2 := by
      rcases eq_or_lt_of_le (norm_nonneg (u t - uStar)) with h0 | hpos
      · rw [← h0, div_zero]; exact (half_pos hε).le
      · exact (div_le_iff₀ hpos).mpr (hN t ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  set eps : ℕ → ℝ := fun t ↦
    ‖(B t).toEuclideanLin.toContinuousLinearMap‖ +
      ‖(C t).toEuclideanLin.toContinuousLinearMap‖ * (‖rem t‖ / ‖u t - uStar‖)
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have h2 : Tendsto
        (fun t ↦ ‖(C t).toEuclideanLin.toContinuousLinearMap‖ * (‖rem t‖ / ‖u t - uStar‖))
        atTop (𝓝 0) := by simpa using hCCLM_norm.mul hrem_ratio
    simpa [eps] using hBCLM_norm.add h2
  refine convergesQSuperlinearlyTo_of_eventually_le_mul heps_lim ?_
  filter_upwards [h_ev_MH, h_ev_H] with t htMH htH
  rw [dist_eq_norm, dist_eq_norm]
  have hstep : u (t + 1) - uStar =
      (B t).toEuclideanLin.toContinuousLinearMap (u t - uStar) -
        (C t).toEuclideanLin.toContinuousLinearMap (rem t) := by
    have hdir : WithLp.toLp 2 (splittingNewtonDir M (hessF (u t)) (WithLp.ofLp (gradF (u t))) t) =
        (A t).toEuclideanLin.toContinuousLinearMap (gradF (u t)) := by
      rw [toEuclideanCLM_apply]; congr 1
      exact splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec htMH htH _ t
    have hgrad_decomp : gradF (u t) = Hstar.toEuclideanLin.toContinuousLinearMap (u t - uStar) +
        rem t := by simp [rem]
    change u t - α t • WithLp.toLp 2
        (splittingNewtonDir M (hessF (u t)) (WithLp.ofLp (gradF (u t))) t) - uStar = _
    rw [hdir, hgrad_decomp, map_add, smul_add]
    simp only [B, C, toEuclideanCLM_sub, toEuclideanCLM_one, toEuclideanCLM_smul,
      toEuclideanCLM_mul, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [hstep]
  have hrem_eq : ‖rem t‖ = (‖rem t‖ / ‖u t - uStar‖) * ‖u t - uStar‖ := by
    by_cases h0 : u t - uStar = 0
    · simp [rem, sub_eq_zero.mp h0, hgrad]
    · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  calc
    ‖(B t).toEuclideanLin.toContinuousLinearMap (u t - uStar) -
        (C t).toEuclideanLin.toContinuousLinearMap (rem t)‖
        ≤ ‖(B t).toEuclideanLin.toContinuousLinearMap (u t - uStar)‖ +
            ‖(C t).toEuclideanLin.toContinuousLinearMap (rem t)‖ := norm_sub_le _ _
    _ ≤ ‖(B t).toEuclideanLin.toContinuousLinearMap‖ * ‖u t - uStar‖ +
            ‖(C t).toEuclideanLin.toContinuousLinearMap‖ * ‖rem t‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ = eps t * ‖u t - uStar‖ := by rw [hrem_eq]; dsimp only [eps]; ring

/-- Quotient-limit form of `Optimization.convergesQSuperlinearlyTo_splittingNewtonIter`:
under the same hypotheses, `‖u (t + 1) - uStar‖ / ‖u t - uStar‖ → 0` as `t → ∞`. -/
theorem tendsto_norm_div_splittingNewtonIter (M : Matrix ι ι ℝ)
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {α : ℕ → ℝ}
    {u₀ uStar : EuclideanSpace ℝ ι}
    (hgrad : gradF uStar = 0)
    (hHstar : (hessF uStar).PosDef)
    (hM : M.PosSemidef)
    (hderiv : HasFDerivAt gradF (hessF uStar).toEuclideanLin.toContinuousLinearMap uStar)
    (hcont : ContinuousAt hessF uStar)
    (hconv : Tendsto (splittingNewtonIter M gradF hessF α u₀) atTop (𝓝 uStar))
    (hα : Tendsto α atTop (𝓝 1)) :
    Tendsto
      (fun t : ℕ ↦ ‖splittingNewtonIter M gradF hessF α u₀ (t + 1) - uStar‖ /
        ‖splittingNewtonIter M gradF hessF α u₀ t - uStar‖)
      atTop (𝓝 0) := by
  simpa only [dist_eq_norm] using
    (convergesQSuperlinearlyTo_splittingNewtonIter M hgrad hHstar hM hderiv hcont hconv
      hα).tendsto_dist_div_zero

/-- **Geometric step-size specialization (`α t = 1 - δ ^ (t + 1)` for `δ ∈ [0, 1)`)**:
if `δ ∈ Set.Ico (0 : ℝ) 1`, then the step-size schedule `α t = 1 - δ ^ (t + 1)` tends to `1`, so
`Optimization.splittingNewtonIter` converges Q-superlinearly to `uStar`. -/
theorem convergesQSuperlinearlyTo_splittingNewtonIter_geomStep (M : Matrix ι ι ℝ)
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {δ : ℝ}
    (hδ : δ ∈ Set.Ico (0 : ℝ) 1) {u₀ uStar : EuclideanSpace ℝ ι}
    (hgrad : gradF uStar = 0)
    (hHstar : (hessF uStar).PosDef)
    (hM : M.PosSemidef)
    (hderiv : HasFDerivAt gradF (hessF uStar).toEuclideanLin.toContinuousLinearMap uStar)
    (hcont : ContinuousAt hessF uStar)
    (hconv : Tendsto
      (splittingNewtonIter M gradF hessF (fun t ↦ 1 - δ ^ (t + 1)) u₀) atTop (𝓝 uStar)) :
    ConvergesQSuperlinearlyTo
      (splittingNewtonIter M gradF hessF (fun t ↦ 1 - δ ^ (t + 1)) u₀) uStar := by
  have hα : Tendsto (fun t : ℕ ↦ 1 - δ ^ (t + 1)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun t : ℕ ↦ δ ^ (t + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1 hδ.2)
    simpa using tendsto_const_nhds.sub hpow
  exact convergesQSuperlinearlyTo_splittingNewtonIter M hgrad hHstar hM hderiv hcont hconv hα

end OuterIteration

/-! ### Positive and Sharpness `Fin 2` Witnesses -/

section Witnesses

private abbrev witnessHessFin2 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]

private noncomputable abbrev witnessGradFin2 :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ witnessHessFin2.toEuclideanLin.toContinuousLinearMap x

private abbrev witnessInitFin2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private lemma witnessHessFin2_posDef : witnessHessFin2.PosDef :=
  PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma witnessInitFin2_ne_zero : witnessInitFin2 ≠ 0 := fun h0 ↦ by
  have h := congrFun (congrArg WithLp.ofLp h0) 0; simp at h

private lemma quad_step_diagonal_fin_two (α : ℝ) (t : ℕ) (u : EuclideanSpace ℝ (Fin 2)) :
    splittingNewtonStep (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessGradFin2
      (fun _ ↦ witnessHessFin2) α t u =
      WithLp.toLp 2 ![
        (1 - α * (1 - (1 / 3 : ℝ) ^ (t + 1))) * u 0,
        (1 - α * (1 - (1 / 5 : ℝ) ^ (t + 1))) * u 1] := by
  have hH_unit : IsUnit witnessHessFin2 := witnessHessFin2_posDef.isUnit
  have hMH_unit : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) + witnessHessFin2) :=
    PosSemidef.one.add_posDef_isUnit witnessHessFin2_posDef
  have hMH_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) + witnessHessFin2 = diagonal ![3, 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessHessFin2] <;> norm_num
  have hMH_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + witnessHessFin2)⁻¹ =
      diagonal ![1 / 3, 1 / 5] := Matrix.inv_eq_right_inv (by
    rw [hMH_eq, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hH_inv_mul : witnessHessFin2⁻¹ * witnessHessFin2 = 1 :=
    nonsing_inv_mul _ (witnessHessFin2.isUnit_iff_isUnit_det.mp hH_unit)
  have hdir : splittingNewtonDir 1 witnessHessFin2 (WithLp.ofLp (witnessGradFin2 u)) t =
      (1 - (diagonal ![1 / 3, 1 / 5]) ^ (t + 1)) *ᵥ WithLp.ofLp u := by
    rw [splittingNewtonDir_eq_one_sub_pow_mul_inv_mulVec hMH_unit hH_unit, hMH_inv, Matrix.mul_one]
    change ((1 - diagonal ![1 / 3, 1 / 5] ^ (t + 1)) * witnessHessFin2⁻¹) *ᵥ
      (witnessHessFin2 *ᵥ WithLp.ofLp u) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hH_inv_mul, Matrix.mul_one]
  rw [splittingNewtonStep_def, hdir]
  ext i; fin_cases i <;> simp [diagonal_pow, sub_mulVec, mulVec_diagonal, Fin.isValue] <;> ring

private lemma tendsto_zero_of_coord_le_two_thirds {u : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hb : ∀ t : ℕ, 0 ≤ u t 0 ∧ u t 0 ≤ (2 / 3 : ℝ) ^ t ∧
      0 ≤ u t 1 ∧ u t 1 ≤ (2 / 3 : ℝ) ^ t) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun t : ℕ ↦ 2 * (2 / 3 : ℝ) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).const_mul 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hpow
  obtain ⟨h0_nn, h0_le, h1_nn, h1_le⟩ := hb t
  have hsq : ‖u t‖ ^ 2 ≤ (2 * (2 / 3 : ℝ) ^ t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0sq : ‖u t 0‖ ^ 2 ≤ ((2 / 3 : ℝ) ^ t) ^ 2 := by
      rw [Real.norm_of_nonneg h0_nn]; exact pow_le_pow_left₀ h0_nn h0_le 2
    have h1sq : ‖u t 1‖ ^ 2 ≤ ((2 / 3 : ℝ) ^ t) ^ 2 := by
      rw [Real.norm_of_nonneg h1_nn]; exact pow_le_pow_left₀ h1_nn h1_le 2
    nlinarith [sq_nonneg ((2 / 3 : ℝ) ^ t)]
  nlinarith [norm_nonneg (u t), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) t]

private lemma inv_pow_succ_bounds (t : ℕ) :
    (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (t + 1) ∧ (1 / 3 : ℝ) ^ (t + 1) ≤ 1 / 3 ∧
      (0 : ℝ) ≤ (1 / 5 : ℝ) ^ (t + 1) ∧ (1 / 5 : ℝ) ^ (t + 1) ≤ 1 / 5 :=
  ⟨by positivity,
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
      (Nat.succ_pos t)).trans_eq (pow_one _),
    by positivity,
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)
      (Nat.succ_pos t)).trans_eq (pow_one _)⟩

/-- **Positive `Fin 2` Q-superlinear witness**: on `EuclideanSpace ℝ (Fin 2)` with quadratic
gradient `gradF u = diagonal ![2, 4] * u`, constant Hessian `H = diagonal ![2, 4]`,
regularization `M = 1`, geometric step schedule `α t = 1 - (1 / 2) ^ (t + 1)`, and nonzero
initial iterate `u₀ = (1, 1)`, the splitting-Newton sequence converges Q-superlinearly to `0`. -/
theorem exists_splittingNewtonIter_qSuperlinear_fin_two :
    ∃ (H M : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      H = diagonal ![2, 4] ∧ M = 1 ∧ u₀ = WithLp.toLp 2 ![1, 1] ∧
      u₀ ≠ 0 ∧ H.PosDef ∧ M.PosSemidef ∧
      Tendsto
        (splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun t ↦ 1 - (1 / 2 : ℝ) ^ (t + 1)) u₀)
        atTop (𝓝 0) ∧
      ConvergesQSuperlinearlyTo
        (splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun t ↦ 1 - (1 / 2 : ℝ) ^ (t + 1)) u₀) 0 := by
  set α : ℕ → ℝ := fun t ↦ 1 - (1 / 2 : ℝ) ^ (t + 1)
  set u : ℕ → EuclideanSpace ℝ (Fin 2) :=
    splittingNewtonIter 1 witnessGradFin2 (fun _ ↦ witnessHessFin2) α witnessInitFin2
  have hbound : ∀ t : ℕ, 0 ≤ u t 0 ∧ u t 0 ≤ (2 / 3 : ℝ) ^ t ∧
      0 ≤ u t 1 ∧ u t 1 ≤ (2 / 3 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp [u, witnessInitFin2]
    | succ t ih =>
      have hstep := quad_step_diagonal_fin_two (α t) t (u t)
      have h0 : u (t + 1) 0 = (1 - α t * (1 - (1 / 3 : ℝ) ^ (t + 1))) * u t 0 := by
        simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 0
      have h1 : u (t + 1) 1 = (1 - α t * (1 - (1 / 5 : ℝ) ^ (t + 1))) * u t 1 := by
        simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 1
      obtain ⟨h3_nn, h3_le, h5_nn, h5_le⟩ := inv_pow_succ_bounds t
      have hhalf_le : (1 / 2 : ℝ) ^ (t + 1) ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (Nat.succ_pos t)
      have hα_ge : (1 / 2 : ℝ) ≤ α t := by dsimp only [α]; linarith
      have hα_le : α t ≤ 1 := by
        dsimp only [α]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (t + 1)]
      refine ⟨h0 ▸ mul_nonneg (by nlinarith) ih.1,
        h0.trans_le ((mul_le_mul (by nlinarith) ih.2.1 ih.1 (by norm_num)).trans_eq
          (pow_succ' _ t).symm),
        h1 ▸ mul_nonneg (by nlinarith) ih.2.2.1,
        h1.trans_le ((mul_le_mul (by nlinarith) ih.2.2.2 ih.2.2.1 (by norm_num)).trans_eq
          (pow_succ' _ t).symm)⟩
  have hconv : Tendsto u atTop (𝓝 0) := tendsto_zero_of_coord_le_two_thirds hbound
  have hsup : ConvergesQSuperlinearlyTo u 0 :=
    convergesQSuperlinearlyTo_splittingNewtonIter_geomStep 1 ⟨by norm_num, by norm_num⟩
      (map_zero _) witnessHessFin2_posDef PosSemidef.one
      (ContinuousLinearMap.hasFDerivAt _) continuousAt_const hconv
  exact ⟨witnessHessFin2, 1, witnessInitFin2, rfl, rfl, rfl,
    witnessInitFin2_ne_zero, witnessHessFin2_posDef, PosSemidef.one, hconv, hsup⟩

/-- **Negative sharpness witness on `Fin 2` (constant step size `α = 1 / 2`)**: keeping all other
hypotheses (`H = diagonal ![2, 4]`, `M = 1`, `u₀ = (1, 1)`) intact while replacing `α t → 1` with
the constant step size `α t = 1 / 2` still yields convergence `u t → 0`, yet Q-superlinear
convergence fails because every step contracts by at least `1 / 2`. -/
theorem exists_splittingNewtonIter_not_qSuperlinear_constStep_fin_two :
    ∃ (H M : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      H = diagonal ![2, 4] ∧ M = 1 ∧ u₀ = WithLp.toLp 2 ![1, 1] ∧
      u₀ ≠ 0 ∧ H.PosDef ∧ M.PosSemidef ∧
      Tendsto
        (splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun _ ↦ 1 / 2) u₀)
        atTop (𝓝 0) ∧
      ¬ ConvergesQSuperlinearlyTo
        (splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun _ ↦ 1 / 2) u₀) 0 := by
  set u : ℕ → EuclideanSpace ℝ (Fin 2) :=
    splittingNewtonIter 1 witnessGradFin2 (fun _ ↦ witnessHessFin2) (fun _ ↦ 1 / 2) witnessInitFin2
  have hcoords : ∀ t : ℕ,
      (1 / 2 : ℝ) ^ t ≤ u t 0 ∧ u t 0 ≤ (2 / 3 : ℝ) ^ t ∧
      (1 / 2 : ℝ) ^ t ≤ u t 1 ∧ u t 1 ≤ (2 / 3 : ℝ) ^ t := fun t ↦ by
    induction t with
    | zero => simp [u, witnessInitFin2]
    | succ t ih =>
      have hstep := quad_step_diagonal_fin_two (1 / 2) t (u t)
      have h0 : u (t + 1) 0 = (1 - (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (t + 1))) * u t 0 := by
        simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 0
      have h1 : u (t + 1) 1 = (1 - (1 / 2 : ℝ) * (1 - (1 / 5 : ℝ) ^ (t + 1))) * u t 1 := by
        simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 1
      obtain ⟨h3_nn, h3_le, h5_nn, h5_le⟩ := inv_pow_succ_bounds t
      have hpow12_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
      refine ⟨(pow_succ' _ t).trans_le ((mul_le_mul (by linarith) ih.1 hpow12_nn
          (by linarith)).trans_eq h0.symm),
        h0.trans_le ((mul_le_mul (by linarith) ih.2.1 (le_trans hpow12_nn ih.1)
          (by norm_num)).trans_eq (pow_succ' _ t).symm),
        (pow_succ' _ t).trans_le ((mul_le_mul (by linarith) ih.2.2.1 hpow12_nn
          (by linarith)).trans_eq h1.symm),
        h1.trans_le ((mul_le_mul (by linarith) ih.2.2.2 (le_trans hpow12_nn ih.2.2.1)
          (by norm_num)).trans_eq (pow_succ' _ t).symm)⟩
  have hconv : Tendsto u atTop (𝓝 0) := tendsto_zero_of_coord_le_two_thirds fun t ↦
    ⟨le_trans (by positivity) (hcoords t).1, (hcoords t).2.1,
      le_trans (by positivity) (hcoords t).2.2.1, (hcoords t).2.2.2⟩
  have hnot_sup : ¬ ConvergesQSuperlinearlyTo u 0 := fun hsup ↦ by
    obtain ⟨t, ht⟩ := (hsup (1 / 4) (by norm_num)).exists
    rw [dist_zero_right, dist_zero_right] at ht
    have hstep := quad_step_diagonal_fin_two (1 / 2) t (u t)
    have h0 : u (t + 1) 0 = (1 - (1 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (t + 1))) * u t 0 := by
      simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 0
    have h1 : u (t + 1) 1 = (1 - (1 / 2 : ℝ) * (1 - (1 / 5 : ℝ) ^ (t + 1))) * u t 1 := by
      simpa [u, splittingNewtonIter_succ] using congrFun (congrArg WithLp.ofLp hstep) 1
    obtain ⟨h3_nn, -, h5_nn, -⟩ := inv_pow_succ_bounds t
    have h0_pos : 0 < u t 0 := lt_of_lt_of_le (by positivity) (hcoords t).1
    have h1_pos : 0 < u t 1 := lt_of_lt_of_le (by positivity) (hcoords t).2.2.1
    have h0_ge : (1 / 2 : ℝ) * u t 0 ≤ u (t + 1) 0 := by rw [h0]; nlinarith
    have h1_ge : (1 / 2 : ℝ) * u t 1 ≤ u (t + 1) 1 := by rw [h1]; nlinarith
    have hnorm_sq_ge : ((1 / 2 : ℝ) * ‖u t‖) ^ 2 ≤ ‖u (t + 1)‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, Real.norm_of_nonneg h0_pos.le, Real.norm_of_nonneg h1_pos.le,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hnorm_pos : 0 < ‖u t‖ := by
      have hsq_pos : 0 < ‖u t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have : 0 < ‖u t 0‖ ^ 2 := sq_pos_of_pos (by rwa [Real.norm_of_nonneg h0_pos.le])
        nlinarith [sq_nonneg ‖u t 1‖]
      nlinarith [norm_nonneg (u t)]
    have hnorm_ge : (1 / 2 : ℝ) * ‖u t‖ ≤ ‖u (t + 1)‖ := by nlinarith [norm_nonneg (u (t + 1))]
    linarith
  exact ⟨witnessHessFin2, 1, witnessInitFin2, rfl, rfl, rfl,
    witnessInitFin2_ne_zero, witnessHessFin2_posDef, PosSemidef.one, hconv, hnot_sup⟩

/-- **Negative sharpness witness on `Fin 2` (boundary geometric parameter `δ = 1`)**: at `δ = 1`,
the geometric step size `α t = 1 - 1 ^ (t + 1) = 0` freezes the iteration at `u₀ = (1, 1) ≠ 0`,
so the sequence neither converges to `0` nor converges Q-superlinearly to `0`. -/
theorem exists_splittingNewtonIter_not_qSuperlinear_geomStep_one_fin_two :
    ∃ (H M : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : EuclideanSpace ℝ (Fin 2)),
      H = diagonal ![2, 4] ∧ M = 1 ∧ u₀ = WithLp.toLp 2 ![1, 1] ∧
      u₀ ≠ 0 ∧ H.PosDef ∧ M.PosSemidef ∧
      (∀ t : ℕ,
        splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun k ↦ 1 - (1 : ℝ) ^ (k + 1)) u₀ t = u₀) ∧
      ¬ ConvergesQSuperlinearlyTo
        (splittingNewtonIter M (fun x ↦ H.toEuclideanLin.toContinuousLinearMap x)
          (fun _ ↦ H) (fun k ↦ 1 - (1 : ℝ) ^ (k + 1)) u₀) 0 := by
  set α : ℕ → ℝ := fun k ↦ 1 - (1 : ℝ) ^ (k + 1)
  have hconst : ∀ t : ℕ, splittingNewtonIter 1 witnessGradFin2 (fun _ ↦ witnessHessFin2)
      α witnessInitFin2 t = witnessInitFin2 := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hα0 : α t = 0 := by simp [α]
      rw [splittingNewtonIter_succ, ih, hα0, splittingNewtonStep_zero_step]
  have hnot_sup : ¬ ConvergesQSuperlinearlyTo
      (splittingNewtonIter 1 witnessGradFin2 (fun _ ↦ witnessHessFin2) α witnessInitFin2) 0 := by
    intro hsup
    have hlim : Tendsto (fun _ : ℕ ↦ witnessInitFin2) atTop (𝓝 0) :=
      hsup.tendsto.congr hconst
    exact witnessInitFin2_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  exact ⟨witnessHessFin2, 1, witnessInitFin2, rfl, rfl, rfl,
    witnessInitFin2_ne_zero, witnessHessFin2_posDef, PosSemidef.one, hconst, hnot_sup⟩

end Witnesses

end Optimization
