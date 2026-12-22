module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Dual
public import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
public import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
public import TauCeti.Analysis.Normed.Lp.PiLp.Sign
public import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
public import TauCeti.Analysis.Normed.Lp.PiLp.Topology

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Inexact Arnoldi Decompositions and Adaptive Inexact GMRES

Algebraic, spectral, and Euclidean perturbation theory for Krylov solvers with inexact matrix-vector
evaluations (`ℝ` and `ℂ` via `[RCLike 𝕜]`):

1. **Inexact Arnoldi decompositions and estimated GMRES residuals (`Matrix.IsInexactSquareArnoldi`,
   `Matrix.gmresEstResidual`)**: decompositions $A V_{[m]} + F = V H$, zero-error bridge to
   `Matrix.IsRectArnoldi`, Galerkin compression, prefix closure, perturbation-matrix and vector
   matvec bridges, rank-at-most-one realizations, and estimated Hessenberg residuals with
   inner-prefix monotonicity.
2. **Exact residual decomposition and Simoncini–Szyld bound**: exact Euclidean residual identity
   $b - A x_m = e_0 + V \tilde{r}(H, \beta) + F y_m$ and norm triangle bounds.
3. **Pseudoinverse spectral norm and Hessenberg prefix coefficient bounds**: universal coercivity
   $\sigma_{\min}^+(M) \|M^+ u\|_2 \le \|u\|_2$, exact spectral norm
   $\|M^+\|_{2 \to 2} = \sigma_{\min}^+(M)^{-1}$, upper-Hessenberg prefix coordinate identity, and
   unconditional product and guarded quotient coefficient bounds.
4. **Adaptive inexact GMRES accuracy, equal split, and singular-value safeguard**: adaptive
   tolerance budgets without division-by-zero degeneracies, equal three-way split
   $(1/3, 1/(3m), 1/3)$, on-the-fly singular-value safeguard at steps $i \le m$, and overestimate
   restart update $(x_0, s) \mapsto (x_i, \sigma_i(H_i))$.
5. **Non-vacuity, sharpness, static-tolerance failure, and overestimate witnesses**: nontrivial
   separation on `Fin 2`, rank-deficient $3 \times 2$ Hessenberg sharpness, static inner-tolerance
   (`τ / 10`) failure, and overestimate failure without restart.

## Main declarations

- `Matrix.IsInexactSquareArnoldi`, `Matrix.isInexactSquareArnoldi_varPrecondBasis_iff`,
  `Matrix.IsInexactSquareArnoldi.of_inexactMatvec`, `Matrix.vecMulVec_star_spec`,
  `Matrix.gmresEstResidual`, `Matrix.IsRectUpperHessenberg.norm_gmresEstResidual_le_submatrix`.
- `Matrix.IsInexactSquareArnoldi.linearResidual_fgmresUpdate_eq`,
  `Matrix.IsInexactSquareArnoldi.norm_linearResidual_fgmresUpdate_le`,
  `Matrix.IsInexactSquareArnoldi.norm_linearResidual_varPrecondBasis_le`.
- `Matrix.minPosSingularValue_mul_norm_pinv_toEuclideanLin_le`, `Matrix.l2_opNorm_pinv_eq`,
  `Matrix.IsRectUpperHessenberg.fgmresCoeff_apply_eq_pinv_pad`,
  `Matrix.IsRectUpperHessenberg.minSingularValue_mul_norm_fgmresCoeff_le`,
  `Matrix.IsRectUpperHessenberg.norm_fgmresCoeff_le_div_minSingularValue`.
- `Matrix.IsInexactSquareArnoldi.norm_linearResidual_le_of_adaptive`,
  `Matrix.IsInexactSquareArnoldi.norm_linearResidual_varPrecond_le_of_bound`,
  `Matrix.IsInexactSquareArnoldi.norm_linearResidual_le_of_equalSplit`,
  `Matrix.IsInexactSquareArnoldi.norm_linearResidual_le_of_safeguard`,
  `Matrix.IsInexactSquareArnoldi.overestimate_restart_safeguard`.
- `Matrix.exists_isInexactSquareArnoldi_and_not_fin_two`,
  `Matrix.exists_isRectUpperHessenberg_minSingularValue_zero`,
  `Matrix.exists_isInexactSquareArnoldi_static_tol_gt_fin_two`,
  `Matrix.exists_isInexactSquareArnoldi_overestimate_gt_fin_two`.

## References

* Michael F. Herbst, Bonan Sun, *Efficient Krylov methods for linear response in plane-wave
  electronic structure calculations*, arXiv:2505.02319 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Inexact Arnoldi decompositions, perturbation bridges, and rank-one realizations -/

section InexactSquareArnoldiSemiring
variable {I R : Type*} [Fintype I] [Semiring R] [StarRing R]

/-- An $m$-step *inexact Arnoldi decomposition* `A * V.firstCols + F = V * H` with `V.IsUnitaryCols`
and `H.IsRectUpperHessenberg`. -/
def IsInexactSquareArnoldi (A : Matrix I I R) {m : ℕ} (F : Matrix I (Fin m) R)
    (V : Matrix I (Fin (m + 1)) R) (H : Matrix (Fin (m + 1)) (Fin m) R) : Prop :=
  V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * V.firstCols + F = V * H

/-- Definitional expansion of `Matrix.IsInexactSquareArnoldi`. -/
theorem isInexactSquareArnoldi_def (A : Matrix I I R) {m : ℕ} (F : Matrix I (Fin m) R)
    (V : Matrix I (Fin (m + 1)) R) (H : Matrix (Fin (m + 1)) (Fin m) R) :
    A.IsInexactSquareArnoldi F V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * V.firstCols + F = V * H := Iff.rfl

/-- Characterization of `Matrix.IsInexactSquareArnoldi` with implicit arguments. -/
theorem isInexactSquareArnoldi_iff {A : Matrix I I R} {m : ℕ}
    {F : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R} :
    A.IsInexactSquareArnoldi F V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * V.firstCols + F = V * H := Iff.rfl

/-- At zero error `F = 0`, `Matrix.IsInexactSquareArnoldi` coincides with `Matrix.IsRectArnoldi`.
-/
theorem isInexactSquareArnoldi_zero_iff_isRectArnoldi {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R} :
    A.IsInexactSquareArnoldi 0 V H ↔ A.IsRectArnoldi V H := by
  rw [isInexactSquareArnoldi_iff, add_zero, isRectArnoldi_iff]

/-- Every rectangular Arnoldi decomposition is an inexact Arnoldi decomposition with `F = 0`. -/
theorem IsRectArnoldi.isInexactSquareArnoldi {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R} (h : A.IsRectArnoldi V H) :
    A.IsInexactSquareArnoldi 0 V H := isInexactSquareArnoldi_zero_iff_isRectArnoldi.mpr h

/-- Galerkin compression identity: `Vᴴ * (A * V.firstCols + F) = H`. -/
theorem IsInexactSquareArnoldi.conjTranspose_mul_add {A : Matrix I I R} {m : ℕ}
    {F : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R}
    (h : A.IsInexactSquareArnoldi F V H) : Vᴴ * (A * V.firstCols + F) = H := by
  rw [h.2.2, ← Matrix.mul_assoc, isUnitaryCols_iff.mp h.1, Matrix.one_mul]

/-- Leading-prefix closure: for `k ≤ m`, restricting `(F, V, H)` preserves
`IsInexactSquareArnoldi`. -/
theorem IsInexactSquareArnoldi.prefix {A : Matrix I I R} {k m : ℕ} (hkm : k ≤ m)
    {F : Matrix I (Fin m) R} {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R}
    (h : A.IsInexactSquareArnoldi F V H) :
    A.IsInexactSquareArnoldi (F.submatrix id (Fin.castLE hkm))
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hkm)))
      (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) := by
  rcases h with ⟨hV, hH, hrel⟩
  have hH' := isRectUpperHessenberg_iff.mp hH
  refine ⟨?_, ?_, ?_⟩
  · rw [isUnitaryCols_iff]; ext r s
    have hVV := congr_fun (congr_fun (isUnitaryCols_iff.mp hV)
      (Fin.castLE (Nat.succ_le_succ hkm) r)) (Fin.castLE (Nat.succ_le_succ hkm) s)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hVV
  · rw [isRectUpperHessenberg_iff]; intro i j hij
    exact hH' (Fin.castLE (Nat.succ_le_succ hkm) i) (Fin.castLE hkm j) (by simpa using hij)
  · ext i j
    have hij := congr_fun (congr_fun hrel i) (Fin.castLE hkm j)
    simp only [Matrix.add_apply, Matrix.mul_apply, firstCols_apply, Matrix.submatrix_apply,
      id_eq] at hij ⊢
    have hcast : Fin.castLE (Nat.succ_le_succ hkm) j.castSucc = (Fin.castLE hkm j).castSucc := rfl
    rw [hcast, hij]; symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hkm))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : k + 1 ≤ (l : ℕ) := by
      by_contra hnot; push Not at hnot; exact hl ⟨⟨l.val, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hH' l (Fin.castLE hkm j) (by simp; omega), mul_zero]

/-- **Simoncini–Szyld matrix-perturbation bridge**:
`A.IsInexactSquareArnoldi (varPrecondBasis E V) V H` holds iff `V.IsUnitaryCols`,
`H.IsRectUpperHessenberg`, and `varPrecondBasis (fun j ↦ A + E j) V = V * H`. -/
theorem isInexactSquareArnoldi_varPrecondBasis_iff (A : Matrix I I R) {m : ℕ}
    (E : Fin m → Matrix I I R) (V : Matrix I (Fin (m + 1)) R) (H : Matrix (Fin (m + 1)) (Fin m) R) :
    A.IsInexactSquareArnoldi (varPrecondBasis E V) V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ varPrecondBasis (fun j ↦ A + E j) V = V * H := by
  have hsum : A * V.firstCols + varPrecondBasis E V = varPrecondBasis (fun j ↦ A + E j) V := by
    ext i j; simp [Matrix.add_apply, Matrix.mul_apply, firstCols_apply, varPrecondBasis_apply,
      mulVec, dotProduct, ← Finset.sum_add_distrib, add_mul]
  rw [isInexactSquareArnoldi_iff, hsum]
end InexactSquareArnoldiSemiring

section InexactSquareArnoldiRing
variable {I R : Type*} [Fintype I] [Ring R] [StarRing R]

/-- **Perturbed-operator constructor**: `varPrecondBasis A_tilde V = V * H` induces
`A.IsInexactSquareArnoldi (varPrecondBasis (fun j ↦ A_tilde j - A) V) V H`. -/
theorem IsInexactSquareArnoldi.of_perturbedMatrices {A : Matrix I I R} {m : ℕ}
    {A_tilde : Fin m → Matrix I I R} {V : Matrix I (Fin (m + 1)) R}
    {H : Matrix (Fin (m + 1)) (Fin m) R} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hrel : varPrecondBasis A_tilde V = V * H) :
    A.IsInexactSquareArnoldi (varPrecondBasis (fun j ↦ A_tilde j - A) V) V H := by
  rw [isInexactSquareArnoldi_varPrecondBasis_iff]
  exact ⟨hV, hH, by simpa only [add_sub_cancel] using hrel⟩

/-- **Columnwise vector-matvec constructor**: if `w j = V *ᵥ fun r ↦ H r j` for all `j : Fin m`,
setting `F i j = w j i - (A *ᵥ fun r ↦ V r j.castSucc) i` yields
`A.IsInexactSquareArnoldi F V H`. -/
theorem IsInexactSquareArnoldi.of_inexactMatvec {A : Matrix I I R} {m : ℕ}
    {V : Matrix I (Fin (m + 1)) R} {H : Matrix (Fin (m + 1)) (Fin m) R}
    (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg) {w : Fin m → I → R}
    (hw : ∀ j : Fin m, w j = V *ᵥ fun r ↦ H r j) :
    A.IsInexactSquareArnoldi (Matrix.of fun i j ↦ w j i - (A *ᵥ fun r ↦ V r j.castSucc) i) V
      H := by
  refine ⟨hV, hH, ?_⟩; ext i j
  simpa [Matrix.add_apply, Matrix.mul_apply, firstCols_apply, mulVec, dotProduct] using
    congr_fun (hw j) i
end InexactSquareArnoldiRing

section RankOneRealization
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma toEuclideanLin_vecMulVec_star (f v u : EuclideanSpace 𝕜 I) :
    (vecMulVec f.ofLp (star v.ofLp)).toEuclideanLin u = ⟪v, u⟫_𝕜 • f := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [toLpLin_apply, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Rank-at-most-one outer-product realization**: for `‖v‖ = 1` and `f : EuclideanSpace 𝕜 I`,
`E = vecMulVec f.ofLp (star v.ofLp)` satisfies `E.toEuclideanLin v = f`, `E.rank ≤ 1` (`= 1` when
`f ≠ 0`), and `‖E‖ = ‖f‖`. -/
theorem vecMulVec_star_spec {v : EuclideanSpace 𝕜 I} (hv : ‖v‖ = 1) (f : EuclideanSpace 𝕜 I) :
    let E : Matrix I I 𝕜 := vecMulVec f.ofLp (star v.ofLp)
    E.toEuclideanLin v = f ∧ E.rank ≤ 1 ∧ (f ≠ 0 → E.rank = 1) ∧ ‖E‖ = ‖f‖ := by
  intro E
  have hEv : E.toEuclideanLin v = f := by
    rw [toEuclideanLin_vecMulVec_star, inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow,
      one_smul]
  have hrank_le : E.rank ≤ 1 := rank_vecMulVec_le f.ofLp (star v.ofLp)
  have hrank_eq : f ≠ 0 → E.rank = 1 := fun hf ↦ le_antisymm hrank_le <| by
    have hEne : E ≠ 0 := fun h0 ↦ hf (by simpa [h0] using hEv.symm)
    rw [E.rank_eq_finrank_range_toEuclideanLin]
    exact Nat.pos_of_ne_zero fun h0 ↦ hEne <|
      Matrix.toEuclideanLin.map_eq_zero_iff.mp
        (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  have hop_le : ‖E‖ ≤ ‖f‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
    have hap : ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) E) u = E.toEuclideanLin u :=
      rfl
    rw [hap, toEuclideanLin_vecMulVec_star, norm_smul]
    calc ‖⟪v, u⟫_𝕜‖ * ‖f‖ ≤ (‖v‖ * ‖u‖) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (norm_inner_le_norm v u) (norm_nonneg f)
      _ = ‖f‖ * ‖u‖ := by rw [hv, one_mul, mul_comm]
  have hop_ge : ‖f‖ ≤ ‖E‖ := by
    have hmul := E.l2_opNorm_mulVec v
    have heq : WithLp.toLp 2 (E *ᵥ v.ofLp) = E.toEuclideanLin v := rfl
    change ‖WithLp.toLp 2 (E *ᵥ v.ofLp)‖ ≤ ‖E‖ * ‖v‖ at hmul
    rwa [heq, hEv, hv, mul_one] at hmul
  exact ⟨hEv, hrank_le, hrank_eq, le_antisymm hop_le hop_ge⟩

/-- Any vector error `f` at a unit vector `v` (`‖v‖ = 1`) is realized as `E.toEuclideanLin v = f`
by a matrix `E : Matrix I I 𝕜` of rank at most `1` (`= 1` if `f ≠ 0`) with `‖E‖ = ‖f‖`. -/
theorem exists_rank_le_one_toEuclideanLin_eq_and_opNorm_eq {v : EuclideanSpace 𝕜 I} (hv : ‖v‖ = 1)
    (f : EuclideanSpace 𝕜 I) :
    ∃ E : Matrix I I 𝕜, E.toEuclideanLin v = f ∧ E.rank ≤ 1 ∧ (f ≠ 0 → E.rank = 1) ∧ ‖E‖ = ‖f‖ :=
  ⟨vecMulVec f.ofLp (star v.ofLp), vecMulVec_star_spec hv f⟩

/-- Every `A.IsInexactSquareArnoldi F V H` over `𝕜` admits rank-`≤ 1` matrices
`E : Fin m → Matrix I I 𝕜` with `F = varPrecondBasis E V` and
`‖E j‖ = ‖WithLp.toLp 2 (fun i ↦ F i j)‖`. -/
theorem IsInexactSquareArnoldi.exists_varPrecondBasis_rank_le_one {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) :
    ∃ E : Fin m → Matrix I I 𝕜, F = varPrecondBasis E V ∧
      ∀ j : Fin m, (E j).rank ≤ 1 ∧ ‖E j‖ = ‖WithLp.toLp 2 (fun i ↦ F i j)‖ := by
  let v : Fin m → EuclideanSpace 𝕜 I := fun j ↦ WithLp.toLp 2 (fun r ↦ V r j.castSucc)
  let f : Fin m → EuclideanSpace 𝕜 I := fun j ↦ WithLp.toLp 2 (fun i ↦ F i j)
  have hv_eq (j : Fin m) : v j = V.toEuclideanLin (EuclideanSpace.single j.castSucc 1) := by
    apply WithLp.ofLp_injective 2; ext r; simp [v, toLpLin_apply, EuclideanSpace.single]
  have hv_norm (j : Fin m) : ‖v j‖ = 1 := by
    rw [hv_eq j, h.1.norm_toEuclideanLin, EuclideanSpace.single, PiLp.norm_single, norm_one]
  refine ⟨fun j ↦ vecMulVec (f j).ofLp (star (v j).ofLp), ?_, fun j ↦
    ⟨(vecMulVec_star_spec (hv_norm j) (f j)).2.1, (vecMulVec_star_spec (hv_norm j) (f j)).2.2.2⟩⟩
  ext i j
  have hi := congr_fun (congr_arg WithLp.ofLp (vecMulVec_star_spec (hv_norm j) (f j)).1) i
  simpa [varPrecondBasis_apply, f, v, toLpLin_apply] using hi.symm
end RankOneRealization

/-! ### 2. Estimated GMRES residuals and inner-prefix monotonicity -/

section GMRESEstResidual
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The *estimated GMRES residual* $\tilde{r}(H, \beta) = \beta e_0 - H y_{\star}(H, \beta)$. -/
noncomputable def gmresEstResidual {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    EuclideanSpace 𝕜 (Fin (m + 1)) :=
  β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β)

/-- Definitional expansion of `Matrix.gmresEstResidual`. -/
theorem gmresEstResidual_def {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    gmresEstResidual H β = β • EuclideanSpace.single 0 1 - H.toEuclideanLin (fgmresCoeff H β) := by
  rfl

@[simp, grind =] theorem gmresEstResidual_zero {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) :
    gmresEstResidual H (0 : 𝕜) = 0 := by simp [gmresEstResidual_def]

@[simp, grind =] theorem gmresEstResidual_zero_matrix {m : ℕ} (β : 𝕜) :
    gmresEstResidual (0 : Matrix (Fin (m + 1)) (Fin m) 𝕜) β = β • EuclideanSpace.single 0 1 := by
  simp [gmresEstResidual_def]

@[simp, grind =] theorem gmresEstResidual_zero_steps (H : Matrix (Fin 1) (Fin 0) 𝕜) (β : 𝕜) :
    gmresEstResidual H β = β • EuclideanSpace.single 0 1 := by
  rw [gmresEstResidual_def, show fgmresCoeff H β = 0 from Subsingleton.elim _ _, map_zero, sub_zero]

/-- At `m = 0` (`H : Matrix (Fin 1) (Fin 0) 𝕜`), `‖gmresEstResidual H β‖ = ‖β‖`. -/
theorem norm_gmresEstResidual_zero_steps (H : Matrix (Fin 1) (Fin 0) 𝕜) (β : 𝕜) :
    ‖gmresEstResidual H β‖ = ‖β‖ := by
  rw [gmresEstResidual_zero_steps, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one,
    mul_one]

/-- Orthogonal projector form `gmresEstResidual H β = (1 - H * H.pinv) (β • single 0 1)`. -/
theorem gmresEstResidual_eq_one_sub_mul_pinv {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    gmresEstResidual H β = (1 - H * H.pinv).toEuclideanLin (β • EuclideanSpace.single 0 1) := by
  rw [gmresEstResidual_def, fgmresCoeff_def, map_sub, LinearMap.sub_apply]
  simp [toEuclideanLin, toLpLin_one, toLpLin_mul_same]

/-- Normal-equations orthogonality: `Hᴴ.toEuclideanLin (gmresEstResidual H β) = 0`. -/
theorem conjTranspose_toEuclideanLin_gmresEstResidual {m : ℕ}
    (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    Hᴴ.toEuclideanLin (gmresEstResidual H β) = 0 := by
  have hnorm := isLeastSquaresSol_iff_normal_eq.mp (isLeastSquaresSol_fgmresCoeff H β)
  rw [gmresEstResidual_def, map_sub, ← hnorm]; simp [toEuclideanLin, toLpLin_mul_same]

/-- Variational optimality: `‖gmresEstResidual H β‖ ≤ ‖β • single 0 1 - H.toEuclideanLin y‖`. -/
theorem norm_gmresEstResidual_le {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜)
    (y : EuclideanSpace 𝕜 (Fin m)) :
    ‖gmresEstResidual H β‖ ≤ ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ := by
  rw [gmresEstResidual_def, norm_sub_rev, norm_sub_rev (β • EuclideanSpace.single 0 1)]
  exact isLeastSquaresSol_fgmresCoeff H β y

/-- Unconditional upper bound `‖gmresEstResidual H β‖ ≤ ‖β‖`. -/
theorem norm_gmresEstResidual_le_norm {m : ℕ} (H : Matrix (Fin (m + 1)) (Fin m) 𝕜) (β : 𝕜) :
    ‖gmresEstResidual H β‖ ≤ ‖β‖ := by
  simpa [norm_smul, EuclideanSpace.single, PiLp.norm_single] using norm_gmresEstResidual_le H β 0

private lemma piLpExtendByZero_smul_single_zero {k m : ℕ} (hkm : k ≤ m) (β : 𝕜) :
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ hkm))
      (β • EuclideanSpace.single 0 1) = β • EuclideanSpace.single 0 1 := by
  apply PiLp.ext; intro i
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply (Nat.succ_le_succ hkm)]
  split_ifs with hi
  · simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, Fin.ext_iff, Fin.val_zero]
  · simp [EuclideanSpace.single, show i ≠ 0 from fun h0 ↦ hi (by simp [h0])]

/-- **Upper-Hessenberg zero-padding equivariance**: for `H.IsRectUpperHessenberg` and `k ≤ m`,
applying `H` to a zero-padded `k`-vector equals zero-padding the `(k + 1) × k` prefix product. -/
theorem IsRectUpperHessenberg.toEuclideanLin_piLpExtendByZero {k m : ℕ} (hkm : k ≤ m)
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg)
    (y : EuclideanSpace 𝕜 (Fin k)) :
    H.toEuclideanLin (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) =
      LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ hkm))
        ((H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)).toEuclideanLin y) := by
  have hH' := isRectUpperHessenberg_iff.mp hH
  apply PiLp.ext; intro i
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply (Nat.succ_le_succ hkm)]
  simp only [PiLp.toLp_apply, toLpLin_apply, mulVec, dotProduct, Matrix.submatrix_apply]
  split_ifs with hi
  · symm
    refine Finset.sum_of_injOn (Fin.castLE hkm)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
    · have hnot : ¬ j.val < k := fun hlt ↦ hj ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hy0 : (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) j = 0 := by
        rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply hkm,
          dite_eq_right_of_eq_false (eq_false hnot)]
      change H i j * (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) j = 0
      rw [hy0, mul_zero]
    · have hyj := LinearIsometry.piLpExtendByZero_apply_apply (p := 2) (𝕜 := 𝕜) (Fin.castLEEmb hkm)
        y j
      change H (Fin.castLE (Nat.succ_le_succ hkm) ⟨i.val, hi⟩) (Fin.castLE hkm j) * y j =
        H i (Fin.castLE hkm j) *
          (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) (Fin.castLEEmb hkm j)
      rw [hyj]; rfl
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.val < k
    · rw [hH' i j (by omega), zero_mul]
    · have hy0 : (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) j = 0 := by
        rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply hkm,
          dite_eq_right_of_eq_false (eq_false hj)]
      change H i j * (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) y) j = 0
      rw [hy0, mul_zero]

/-- **Inner-prefix monotonicity of `gmresEstResidual`** for upper-Hessenberg `H` (`k ≤ m`). -/
theorem IsRectUpperHessenberg.norm_gmresEstResidual_le_submatrix {k m : ℕ} (hkm : k ≤ m)
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg) (β : 𝕜) :
    ‖gmresEstResidual H β‖ ≤
      ‖gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β‖ := by
  let H_k := H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)
  let y_pad := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hkm) (fgmresCoeff H_k β)
  calc ‖gmresEstResidual H β‖
      ≤ ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y_pad‖ := norm_gmresEstResidual_le H β _
    _ = ‖LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ hkm))
          (gmresEstResidual H_k β)‖ := by
        rw [← piLpExtendByZero_smul_single_zero hkm β,
          hH.toEuclideanLin_piLpExtendByZero hkm (fgmresCoeff H_k β), ← map_sub,
          gmresEstResidual_def]
    _ = ‖gmresEstResidual H_k β‖ := LinearIsometry.norm_map _ _

/-- Under `A.IsInexactSquareArnoldi F V H`, `‖gmresEstResidual H β‖` decreases across prefixes
`k ≤ m`. -/
theorem IsInexactSquareArnoldi.norm_gmresEstResidual_le_prefix {I : Type*} [Fintype I]
    {A : Matrix I I 𝕜} {k m : ℕ} (hkm : k ≤ m) {F : Matrix I (Fin m) 𝕜}
    {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) (β : 𝕜) :
    ‖gmresEstResidual H β‖ ≤
      ‖gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ hkm)) (Fin.castLE hkm)) β‖ :=
  h.2.1.norm_gmresEstResidual_le_submatrix hkm β
end GMRESEstResidual

/-! ### 3. True residual decomposition and Simoncini–Szyld bound -/

section TrueResidualBound
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Exact inexact-Arnoldi residual decomposition**: for `(b - A x₀) - e₀ = β • V e₀`,
`A.linearResidual b (x₀ + V.firstCols y) = e₀ + V (β e₀ - H y) + F y`. -/
theorem IsInexactSquareArnoldi.linearResidual_add_toEuclideanLin_eq {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (y : EuclideanSpace 𝕜 (Fin m)) :
    A.linearResidual b (x₀ + V.firstCols.toEuclideanLin y) =
      e₀ + V.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) +
        F.toEuclideanLin y := by
  have hb : b - A.toEuclideanLin x₀ = e₀ + β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rw [← hres₀]; abel
  have hAV : A.toEuclideanLin (V.firstCols.toEuclideanLin y) =
      V.toEuclideanLin (H.toEuclideanLin y) - F.toEuclideanLin y := by
    have hcomp : (A * V.firstCols + F).toEuclideanLin y = (V * H).toEuclideanLin y := by rw [h.2.2]
    rw [map_add, LinearMap.add_apply] at hcomp
    have hmul : (A * V.firstCols).toEuclideanLin y =
        A.toEuclideanLin (V.firstCols.toEuclideanLin y) ∧
        (V * H).toEuclideanLin y = V.toEuclideanLin (H.toEuclideanLin y) := by
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hmul.1, hmul.2] at hcomp; exact eq_sub_of_add_eq hcomp
  rw [linearResidual_def, map_add, sub_add_eq_sub_sub, hb, hAV, map_sub, map_smul]; abel

/-- **Exact Euclidean residual identity for inexact GMRES**:
`A.linearResidual b (fgmresUpdate x₀ V.firstCols H β) =
  e₀ + V (gmresEstResidual H β) + F (fgmresCoeff H β)`. -/
theorem IsInexactSquareArnoldi.linearResidual_fgmresUpdate_eq {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    A.linearResidual b (fgmresUpdate x₀ V.firstCols H β) =
      e₀ + V.toEuclideanLin (gmresEstResidual H β) + F.toEuclideanLin (fgmresCoeff H β) := by
  rw [fgmresUpdate_def, gmresEstResidual_def]
  exact h.linearResidual_add_toEuclideanLin_eq hres₀ (fgmresCoeff H β)

omit [Fintype I] [DecidableEq I] in
private lemma toEuclideanLin_eq_sum_cols {m : ℕ} (F : Matrix I (Fin m) 𝕜)
    (y : EuclideanSpace 𝕜 (Fin m)) :
    F.toEuclideanLin y = ∑ j : Fin m, y j • WithLp.toLp 2 (fun i ↦ F i j) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Simoncini–Szyld residual norm triangle bound**:
`‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤
  ‖e₀‖ + ‖gmresEstResidual H β‖ + ∑ j, ‖F_{·, j}‖ * ‖fgmresCoeff H β j‖`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_fgmresUpdate_le {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤
      ‖e₀‖ + ‖gmresEstResidual H β‖ +
        ∑ j : Fin m, ‖WithLp.toLp 2 (fun i ↦ F i j)‖ * ‖fgmresCoeff H β j‖ := by
  rw [h.linearResidual_fgmresUpdate_eq hres₀]
  calc ‖e₀ + V.toEuclideanLin (gmresEstResidual H β) + F.toEuclideanLin (fgmresCoeff H β)‖
      ≤ ‖e₀‖ + ‖V.toEuclideanLin (gmresEstResidual H β)‖ +
          ‖F.toEuclideanLin (fgmresCoeff H β)‖ := norm_add₃_le
    _ = ‖e₀‖ + ‖gmresEstResidual H β‖ + ‖F.toEuclideanLin (fgmresCoeff H β)‖ := by
        rw [h.1.norm_toEuclideanLin]
    _ ≤ ‖e₀‖ + ‖gmresEstResidual H β‖ +
          ∑ j : Fin m, ‖WithLp.toLp 2 (fun i ↦ F i j)‖ * ‖fgmresCoeff H β j‖ := by
        gcongr; rw [toEuclideanLin_eq_sum_cols]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
        rw [norm_smul, mul_comm]

/-- **Simoncini–Szyld perturbation-matrix residual norm bound** for `E₀` and `E`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_varPrecondBasis_le {A E₀ : Matrix I I 𝕜}
    {m : ℕ} {E : Fin m → Matrix I I 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi (varPrecondBasis E V) V H) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - (A + E₀).toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1)) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤
      ‖E₀.toEuclideanLin x₀‖ + ‖gmresEstResidual H β‖ +
        ∑ j : Fin m, ‖(E j).toEuclideanLin (WithLp.toLp 2 (fun r ↦ V r j.castSucc))‖ *
          ‖fgmresCoeff H β j‖ := by
  have hres₀' : (b - A.toEuclideanLin x₀) - E₀.toEuclideanLin x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rwa [map_add, LinearMap.add_apply, sub_add_eq_sub_sub] at hres₀
  have hcol (j : Fin m) : WithLp.toLp 2 (fun i ↦ varPrecondBasis E V i j) =
      (E j).toEuclideanLin (WithLp.toLp 2 (fun r ↦ V r j.castSucc)) := by
    apply WithLp.ofLp_injective 2; ext i; simp [varPrecondBasis_apply, toLpLin_apply]
  simpa only [hcol] using h.norm_linearResidual_fgmresUpdate_le hres₀'
end TrueResidualBound

/-! ### 4. Pseudoinverse spectral norm and Hessenberg prefix coefficient bounds -/

section PseudoinverseNormBounds
variable {p q 𝕜 : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [RCLike 𝕜]

/-- **Pseudoinverse coercivity**: `M.minPosSingularValue * ‖M.pinv.toEuclideanLin u‖ ≤ ‖u‖`. -/
theorem minPosSingularValue_mul_norm_pinv_toEuclideanLin_le (M : Matrix p q 𝕜)
    (u : EuclideanSpace 𝕜 p) :
    M.minPosSingularValue * ‖M.pinv.toEuclideanLin u‖ ≤ ‖u‖ := by
  let v := M.pinv.toEuclideanLin u
  have hpinv : M.pinv = Mᴴ * M.pinvᴴ * M.pinv := by
    calc M.pinv = (M.pinv * M) * M.pinv := (pinv_mul_self_mul_pinv M).symm
      _ = (M.pinv * M)ᴴ * M.pinv := by rw [(isHermitian_pinv_mul M).eq]
      _ = Mᴴ * M.pinvᴴ * M.pinv := by rw [conjTranspose_mul]
  have hv_mem : v ∈ (LinearMap.ker M.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    have hv_eq : v = Mᴴ.toEuclideanLin ((M.pinvᴴ * M.pinv).toEuclideanLin u) := by
      dsimp only [v]; conv_lhs => rw [hpinv]
      simp [toEuclideanLin, toLpLin_mul_same, Matrix.mul_assoc]
    rw [hv_eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      LinearMap.mem_ker.mp hz, inner_zero_left]
  have hpyth := norm_toEuclideanLin_sub_sq_eq_pinv M u 0
  simp only [map_zero, zero_sub, map_neg, norm_neg] at hpyth
  have hMv_le : ‖M.toEuclideanLin v‖ ≤ ‖u‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖(1 - M * M.pinv).toEuclideanLin u‖]
  exact (M.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hv_mem).trans hMv_le

/-- Euclidean spectral norm upper bound `‖M.pinv‖ ≤ (M.minPosSingularValue)⁻¹` for all `M`. -/
theorem l2_opNorm_pinv_le_inv_minPosSingularValue (M : Matrix p q 𝕜) :
    ‖M.pinv‖ ≤ (M.minPosSingularValue)⁻¹ := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hσ : 0 < M.minPosSingularValue := minPosSingularValue_pos_iff.mpr hM
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ.le) fun u ↦ ?_
    have hap : ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M.pinv) u =
        M.pinv.toEuclideanLin u := rfl
    rw [hap]
    exact (le_inv_mul_iff₀ hσ).mpr (minPosSingularValue_mul_norm_pinv_toEuclideanLin_le M u)

/-- **Exact Euclidean spectral norm of `M.pinv`**: `‖M.pinv‖ = (M.minPosSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq (M : Matrix p q 𝕜) : ‖M.pinv‖ = (M.minPosSingularValue)⁻¹ := by
  refine le_antisymm (l2_opNorm_pinv_le_inv_minPosSingularValue M) ?_
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hσ : 0 < M.minPosSingularValue := minPosSingularValue_pos_iff.mpr hM
    have hrank_pos : 0 < M.rank := by
      rw [minPosSingularValue_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
        ← M.rank_eq_finrank_range_toEuclideanLin] at hσ; omega
    have hlt : M.rank - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 q) := by
      have hle : M.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 q) := by
        rw [M.rank_eq_finrank_range_toEuclideanLin]; exact M.toEuclideanLin.finrank_range_le
      omega
    let idx : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 q)) := ⟨M.rank - 1, hlt⟩
    let w : EuclideanSpace 𝕜 q := M.toEuclideanLin.rightSingularBasis idx
    have hw_norm : ‖w‖ = 1 := M.toEuclideanLin.rightSingularBasis.norm_eq_one idx
    have hMw_norm : ‖M.toEuclideanLin w‖ = M.minPosSingularValue := by
      rw [M.toEuclideanLin.norm_apply_rightSingularBasis idx, minPosSingularValue_def]
    have heig : (Mᴴ * M).toEuclideanLin w = ((M.minPosSingularValue ^ 2 : ℝ) : 𝕜) • w := by
      have hadj := M.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx
      change M.toEuclideanLin.adjoint (M.toEuclideanLin w) =
        ((M.toEuclideanLin.singularValues idx.val ^ 2 : ℝ) : 𝕜) • w at hadj
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← minPosSingularValue_def] at hadj
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hadj
    have hpinvM : (M.pinv * M) * (Mᴴ * M) = Mᴴ * M := by
      have h1 : (M.pinv * M) * Mᴴ = Mᴴ := by
        calc (M.pinv * M) * Mᴴ = (M.pinv * M)ᴴ * Mᴴ := by rw [(isHermitian_pinv_mul M).eq]
          _ = (M * (M.pinv * M))ᴴ := by rw [← conjTranspose_mul]
          _ = (M * M.pinv * M)ᴴ := by rw [Matrix.mul_assoc]
          _ = Mᴴ := by rw [mul_pinv_mul_self]
      rw [← Matrix.mul_assoc, h1]
    have hrecover : M.pinv.toEuclideanLin (M.toEuclideanLin w) = w := by
      have h2 : (M.pinv * M).toEuclideanLin (((M.minPosSingularValue ^ 2 : ℝ) : 𝕜) • w) =
          ((M.minPosSingularValue ^ 2 : ℝ) : 𝕜) • w := by
        rw [← heig, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hpinvM]
      rw [map_smul] at h2
      have hne : ((M.minPosSingularValue ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (pow_pos hσ 2).ne'
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
        smul_right_injective _ hne h2
    have hmul := M.pinv.l2_opNorm_mulVec (M.toEuclideanLin w)
    have heq : WithLp.toLp 2 (M.pinv *ᵥ (M.toEuclideanLin w).ofLp) =
        M.pinv.toEuclideanLin (M.toEuclideanLin w) := rfl
    change ‖WithLp.toLp 2 (M.pinv *ᵥ (M.toEuclideanLin w).ofLp)‖ ≤
      ‖M.pinv‖ * ‖M.toEuclideanLin w‖ at hmul
    rw [heq, hrecover, hw_norm, hMw_norm] at hmul
    exact (inv_le_iff_one_le_mul₀' hσ).mpr (by rwa [mul_comm])

/-- When `0 < M.minSingularValue`, `‖M.pinv.toEuclideanLin u‖ ≤ ‖u‖ / M.minSingularValue`. -/
theorem norm_pinv_toEuclideanLin_le_div_minSingularValue {M : Matrix p q 𝕜}
    (hσ : 0 < M.minSingularValue) (u : EuclideanSpace 𝕜 p) :
    ‖M.pinv.toEuclideanLin u‖ ≤ ‖u‖ / M.minSingularValue := by
  have hle := minPosSingularValue_mul_norm_pinv_toEuclideanLin_le M u
  rw [M.minPosSingularValue_eq_minSingularValue_of_injective (M.minSingularValue_pos_iff.mp hσ).2,
    mul_comm] at hle
  exact (le_div_iff₀ hσ).mpr hle

/-- When `0 < M.minSingularValue`, `‖M.pinv‖ ≤ (M.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_le_inv_minSingularValue {M : Matrix p q 𝕜} (hσ : 0 < M.minSingularValue) :
    ‖M.pinv‖ ≤ (M.minSingularValue)⁻¹ := by
  rw [← M.minPosSingularValue_eq_minSingularValue_of_injective (M.minSingularValue_pos_iff.mp hσ).2]
  exact l2_opNorm_pinv_le_inv_minPosSingularValue M

/-- When `0 < M.minSingularValue`, `‖M.pinv‖ = (M.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue {M : Matrix p q 𝕜} (hσ : 0 < M.minSingularValue) :
    ‖M.pinv‖ = (M.minSingularValue)⁻¹ := by
  rw [l2_opNorm_pinv_eq,
    M.minPosSingularValue_eq_minSingularValue_of_injective (M.minSingularValue_pos_iff.mp hσ).2]
end PseudoinverseNormBounds

section HessenbergCoeffBound
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hessenberg prefix coordinate identity**: for `H.IsRectUpperHessenberg` and injective
`H.toEuclideanLin`, `fgmresCoeff H β j` equals `(H.pinv (pad (gmresEstResidual H_j β))) j`. -/
theorem IsRectUpperHessenberg.fgmresCoeff_apply_eq_pinv_pad {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg)
    (hinj : Function.Injective H.toEuclideanLin) (β : 𝕜) (j : Fin m) :
    fgmresCoeff H β j =
      (H.pinv.toEuclideanLin
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ j.isLt.le))
          (gmresEstResidual
            (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β)))
        j := by
  let H_j := H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)
  let z := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb j.isLt.le) (fgmresCoeff H_j β)
  have hpinv_Hz : H.pinv.toEuclideanLin (H.toEuclideanLin z) = z := hinj <| by
    have hcomp : (H * H.pinv * H).toEuclideanLin z = H.toEuclideanLin z := by rw [mul_pinv_mul_self]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  have hzj : z j = 0 := by simp [z, LinearIsometry.piLpExtendByZero_castLEEmb_apply j.isLt.le]
  have hpad : β • EuclideanSpace.single 0 1 - H.toEuclideanLin z =
      LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ j.isLt.le))
        (gmresEstResidual H_j β) := by
    rw [← piLpExtendByZero_smul_single_zero j.isLt.le β,
      hH.toEuclideanLin_piLpExtendByZero j.isLt.le (fgmresCoeff H_j β), ← map_sub,
      gmresEstResidual_def]
  rw [← hpad, map_sub, PiLp.sub_apply, hpinv_Hz, hzj, sub_zero, fgmresCoeff_def]

/-- Guarded `0 < H.minSingularValue` form of `fgmresCoeff_apply_eq_pinv_pad`. -/
theorem IsRectUpperHessenberg.fgmresCoeff_apply_eq_pinv_pad_of_pos {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg)
    (hσ : 0 < H.minSingularValue) (β : 𝕜) (j : Fin m) :
    fgmresCoeff H β j =
      (H.pinv.toEuclideanLin
        (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ j.isLt.le))
          (gmresEstResidual
            (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β)))
        j :=
  hH.fgmresCoeff_apply_eq_pinv_pad (H.minSingularValue_pos_iff.mp hσ).2 β j

/-- **Unconditional division-free Hessenberg coefficient bound** (valid for rank-deficient `H`):
`H.minSingularValue * ‖fgmresCoeff H β j‖ ≤ ‖gmresEstResidual H_j β‖`. -/
theorem IsRectUpperHessenberg.minSingularValue_mul_norm_fgmresCoeff_le {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg) (β : 𝕜) (j : Fin m) :
    H.minSingularValue * ‖fgmresCoeff H β j‖ ≤
      ‖gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖ := by
  rcases H.minSingularValue_nonneg.eq_or_lt with h0 | hσ
  · rw [← h0, zero_mul]; exact norm_nonneg _
  · have hinj : Function.Injective H.toEuclideanLin := (H.minSingularValue_pos_iff.mp hσ).2
    let u := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb (Nat.succ_le_succ j.isLt.le))
      (gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β)
    calc H.minSingularValue * ‖fgmresCoeff H β j‖
        = H.minPosSingularValue * ‖(H.pinv.toEuclideanLin u) j‖ := by
          rw [H.minPosSingularValue_eq_minSingularValue_of_injective hinj,
            hH.fgmresCoeff_apply_eq_pinv_pad hinj β j]
      _ ≤ H.minPosSingularValue * ‖H.pinv.toEuclideanLin u‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) H.minPosSingularValue_nonneg
      _ ≤ ‖u‖ := minPosSingularValue_mul_norm_pinv_toEuclideanLin_le H u
      _ = _ := LinearIsometry.norm_map _ _

/-- **Guarded Hessenberg coefficient bound**: under `0 < H.minSingularValue`,
`‖fgmresCoeff H β j‖ ≤ ‖gmresEstResidual H_j β‖ / H.minSingularValue`. -/
theorem IsRectUpperHessenberg.norm_fgmresCoeff_le_div_minSingularValue {m : ℕ}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (hH : H.IsRectUpperHessenberg)
    (hσ : 0 < H.minSingularValue) (β : 𝕜) (j : Fin m) :
    ‖fgmresCoeff H β j‖ ≤
      ‖gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖ /
        H.minSingularValue := by
  refine (le_div_iff₀ hσ).mpr ?_
  rw [mul_comm]; exact hH.minSingularValue_mul_norm_fgmresCoeff_le β j
end HessenbergCoeffBound

/-! ### 5. Adaptive inexact GMRES accuracy, equal split, and singular-value safeguard -/

section AdaptiveInexactGMRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Adaptive inexact GMRES accuracy theorem (guarded implication form)**: for
`0 < H.minSingularValue`, `0 ≤ τ`, `∀ j, 0 ≤ c j`, and `c₀ + (∑ j, c j) + c_end ≤ 1`, if
`‖e₀‖ ≤ c₀ * τ`, `‖gmresEstResidual H β‖ ≤ c_end * τ`, and each column error satisfies
`‖F_{·, j}‖ ≤ c j * (H.minSingularValue / ‖gmresEstResidual H_j β‖) * τ` whenever
`gmresEstResidual H_j β ≠ 0`, then `‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_le_of_adaptive {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) (hσ : 0 < H.minSingularValue)
    {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ c₀ c_end : ℝ} {c : Fin m → ℝ} (hτ : 0 ≤ τ) (hc : ∀ j : Fin m, 0 ≤ c j)
    (hsum : c₀ + (∑ j : Fin m, c j) + c_end ≤ 1) (he₀ : ‖e₀‖ ≤ c₀ * τ)
    (hf : ∀ j : Fin m, gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
      (Fin.castLE j.isLt.le)) β ≠ 0 → ‖WithLp.toLp 2 (fun i ↦ F i j)‖ ≤ c j * (H.minSingularValue /
        ‖gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
          (Fin.castLE j.isLt.le)) β‖) * τ)
    (hend : ‖gmresEstResidual H β‖ ≤ c_end * τ) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hterm (j : Fin m) : ‖WithLp.toLp 2 (fun i ↦ F i j)‖ * ‖fgmresCoeff H β j‖ ≤ c j * τ := by
    let r_j := gmresEstResidual
      (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β
    by_cases hr : r_j = 0
    · have hcoeff0 : H.minSingularValue * ‖fgmresCoeff H β j‖ ≤ 0 := by
        simpa [r_j, hr] using h.2.1.minSingularValue_mul_norm_fgmresCoeff_le β j
      have hy0 : ‖fgmresCoeff H β j‖ = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hcoeff0 hσ) (norm_nonneg _)
      rw [hy0, mul_zero]; exact mul_nonneg (hc j) hτ
    · have hr_pos : 0 < ‖r_j‖ := norm_pos_iff.mpr hr
      calc ‖WithLp.toLp 2 (fun i ↦ F i j)‖ * ‖fgmresCoeff H β j‖
          ≤ (c j * (H.minSingularValue / ‖r_j‖) * τ) * (‖r_j‖ / H.minSingularValue) :=
            mul_le_mul (hf j hr) (h.2.1.norm_fgmresCoeff_le_div_minSingularValue hσ β j)
              (norm_nonneg _) (mul_nonneg (mul_nonneg (hc j) (div_nonneg hσ.le hr_pos.le)) hτ)
        _ = c j * τ := by
            have hσ_ne : H.minSingularValue ≠ 0 := hσ.ne'
            have hr_ne : ‖r_j‖ ≠ 0 := hr_pos.ne'
            field_simp
  calc ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖
      ≤ ‖e₀‖ + ‖gmresEstResidual H β‖ +
          ∑ j : Fin m, ‖WithLp.toLp 2 (fun i ↦ F i j)‖ * ‖fgmresCoeff H β j‖ :=
        h.norm_linearResidual_fgmresUpdate_le hres₀
    _ ≤ c₀ * τ + c_end * τ + ∑ j : Fin m, c j * τ :=
        add_le_add (add_le_add he₀ hend) (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = (c₀ + (∑ j : Fin m, c j) + c_end) * τ := by rw [← Finset.sum_mul]; ring
    _ ≤ 1 * τ := mul_le_mul_of_nonneg_right hsum hτ
    _ = τ := one_mul τ

/-- **Adaptive inexact GMRES accuracy theorem (direct quantifier form)**. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_le_of_bound {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) (hσ : 0 < H.minSingularValue)
    {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ c₀ c_end : ℝ} {c : Fin m → ℝ} (hτ : 0 ≤ τ) (hc : ∀ j : Fin m, 0 ≤ c j)
    (hsum : c₀ + (∑ j : Fin m, c j) + c_end ≤ 1) (he₀ : ‖e₀‖ ≤ c₀ * τ)
    (hf : ∀ j : Fin m, ‖WithLp.toLp 2 (fun i ↦ F i j)‖ ≤ c j * (H.minSingularValue /
      ‖gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
        (Fin.castLE j.isLt.le)) β‖) * τ)
    (hend : ‖gmresEstResidual H β‖ ≤ c_end * τ) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ :=
  h.norm_linearResidual_le_of_adaptive hσ hres₀ hτ hc hsum he₀ (fun j _ ↦ hf j) hend

/-- **Simoncini–Szyld adaptive accuracy corollary (guarded error-matrix form)** for `E₀` and `E`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_varPrecond_le_of_adaptive {A E₀ : Matrix I I 𝕜}
    {m : ℕ} {E : Fin m → Matrix I I 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsInexactSquareArnoldi (varPrecondBasis E V) V H)
    (hσ : 0 < H.minSingularValue) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - (A + E₀).toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ c₀ c_end : ℝ} {c : Fin m → ℝ} (hτ : 0 ≤ τ) (hc : ∀ j : Fin m, 0 ≤ c j)
    (hsum : c₀ + (∑ j : Fin m, c j) + c_end ≤ 1) (he₀ : ‖E₀.toEuclideanLin x₀‖ ≤ c₀ * τ)
    (hE : ∀ j : Fin m, gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
      (Fin.castLE j.isLt.le)) β ≠ 0 →
        ‖(E j).toEuclideanLin (WithLp.toLp 2 (fun r ↦ V r j.castSucc))‖ ≤ c j *
          (H.minSingularValue / ‖gmresEstResidual (H.submatrix
            (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) * τ)
    (hend : ‖gmresEstResidual H β‖ ≤ c_end * τ) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hres₀' : (b - A.toEuclideanLin x₀) - E₀.toEuclideanLin x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    rwa [map_add, LinearMap.add_apply, sub_add_eq_sub_sub] at hres₀
  have hcol (j : Fin m) : WithLp.toLp 2 (fun i ↦ varPrecondBasis E V i j) =
      (E j).toEuclideanLin (WithLp.toLp 2 (fun r ↦ V r j.castSucc)) := by
    apply WithLp.ofLp_injective 2; ext i; simp [varPrecondBasis_apply, toLpLin_apply]
  exact h.norm_linearResidual_le_of_adaptive hσ hres₀' hτ hc hsum he₀
    (fun j hj ↦ by rw [hcol j]; exact hE j hj) hend

/-- **Simoncini–Szyld adaptive accuracy corollary (direct error-matrix form)** for `E₀` and `E`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_varPrecond_le_of_bound {A E₀ : Matrix I I 𝕜}
    {m : ℕ} {E : Fin m → Matrix I I 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜}
    {H : Matrix (Fin (m + 1)) (Fin m) 𝕜} (h : A.IsInexactSquareArnoldi (varPrecondBasis E V) V H)
    (hσ : 0 < H.minSingularValue) {b x₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : b - (A + E₀).toEuclideanLin x₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ c₀ c_end : ℝ} {c : Fin m → ℝ} (hτ : 0 ≤ τ) (hc : ∀ j : Fin m, 0 ≤ c j)
    (hsum : c₀ + (∑ j : Fin m, c j) + c_end ≤ 1) (he₀ : ‖E₀.toEuclideanLin x₀‖ ≤ c₀ * τ)
    (hE : ∀ j : Fin m, ‖(E j).toEuclideanLin (WithLp.toLp 2 (fun r ↦ V r j.castSucc))‖ ≤
      c j * (H.minSingularValue / ‖gmresEstResidual (H.submatrix
        (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖) * τ)
    (hend : ‖gmresEstResidual H β‖ ≤ c_end * τ) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ :=
  h.norm_linearResidual_varPrecond_le_of_adaptive hσ hres₀ hτ hc hsum he₀ (fun j _ ↦ hE j) hend

private lemma sum_inv_three_mul_card_eq_one {m : ℕ} (hm : 1 ≤ m) :
    (1 / 3 : ℝ) + (∑ _ : Fin m, 1 / (3 * (m : ℝ))) + 1 / 3 = 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_ne]; ring

/-- **Equal three-way adaptive accuracy specialization** (`1 / 3`, `1 / (3 * m)`, `1 / 3`). -/
theorem IsInexactSquareArnoldi.norm_linearResidual_le_of_equalSplit {A : Matrix I I 𝕜} {m : ℕ}
    {F : Matrix I (Fin m) 𝕜} {V : Matrix I (Fin (m + 1)) 𝕜} {H : Matrix (Fin (m + 1)) (Fin m) 𝕜}
    (h : A.IsInexactSquareArnoldi F V H) (hσ : 0 < H.minSingularValue)
    {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ : ℝ} (he₀ : ‖e₀‖ ≤ τ / 3)
    (hf : ∀ j : Fin m, gmresEstResidual (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
      (Fin.castLE j.isLt.le)) β ≠ 0 → ‖WithLp.toLp 2 (fun i ↦ F i j)‖ ≤
        (H.minSingularValue / (3 * (m : ℝ))) * (τ / ‖gmresEstResidual (H.submatrix
          (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖))
    (hend : ‖gmresEstResidual H β‖ ≤ τ / 3) :
    ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have hτ : 0 ≤ τ := by linarith [norm_nonneg e₀]
  have hm : 1 ≤ m := Fin.pos (H.minSingularValue_pos_iff.mp hσ).1.some
  refine h.norm_linearResidual_le_of_adaptive hσ hres₀ hτ (fun _ ↦ by positivity)
    (sum_inv_three_mul_card_eq_one hm).le (by linarith)
    (fun j hj ↦ (hf j hj).trans_eq (by ring)) (by linarith)

/-- **On-the-fly singular-value safeguard guarantee**: for `i ≤ m`, `0 < s ≤ H_i.minSingularValue`,
`‖e₀‖ ≤ τ / 3`, `‖gmresEstResidual H_i β‖ ≤ τ / 3`, and step tolerances
`(s / (3 * m)) * (τ / ‖gmresEstResidual H_j β‖)`, the `i`-step iterate has residual `≤ τ`. -/
theorem IsInexactSquareArnoldi.norm_linearResidual_le_of_safeguard {A : Matrix I I 𝕜} {i m : ℕ}
    (him : i ≤ m) {F_i : Matrix I (Fin i) 𝕜} {V_i : Matrix I (Fin (i + 1)) 𝕜}
    {H_i : Matrix (Fin (i + 1)) (Fin i) 𝕜} (h : A.IsInexactSquareArnoldi F_i V_i H_i)
    {b x₀ e₀ : EuclideanSpace 𝕜 I} {β : 𝕜}
    (hres₀ : (b - A.toEuclideanLin x₀) - e₀ = β • V_i.toEuclideanLin (EuclideanSpace.single 0 1))
    {s τ : ℝ} (hs : 0 < s) (hsH : s ≤ H_i.minSingularValue) (he₀ : ‖e₀‖ ≤ τ / 3)
    (hf : ∀ j : Fin i, gmresEstResidual (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
      (Fin.castLE j.isLt.le)) β ≠ 0 → ‖WithLp.toLp 2 (fun r ↦ F_i r j)‖ ≤
        (s / (3 * (m : ℝ))) * (τ / ‖gmresEstResidual (H_i.submatrix
          (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖))
    (hend : ‖gmresEstResidual H_i β‖ ≤ τ / 3) :
    ‖A.linearResidual b (fgmresUpdate x₀ V_i.firstCols H_i β)‖ ≤ τ := by
  have hσ : 0 < H_i.minSingularValue := hs.trans_le hsH
  have hτ : 0 ≤ τ := by linarith [norm_nonneg e₀]
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Fin.pos (H_i.minSingularValue_pos_iff.mp hσ).1.some) him)
  have hbudget : (1 / 3 : ℝ) + (∑ _ : Fin i, 1 / (3 * (m : ℝ))) + 1 / 3 ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have him_cast : (i : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr him
    have hle : (i : ℝ) * (1 / (3 * (m : ℝ))) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  refine h.norm_linearResidual_le_of_adaptive hσ hres₀ hτ (fun _ ↦ by positivity) hbudget
    (by linarith) (fun j hj ↦ ?_) (by linarith)
  let r_j := gmresEstResidual
    (H_i.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β
  calc ‖WithLp.toLp 2 (fun r ↦ F_i r j)‖ ≤ (s / (3 * (m : ℝ))) * (τ / ‖r_j‖) := hf j hj
    _ ≤ (H_i.minSingularValue / (3 * (m : ℝ))) * (τ / ‖r_j‖) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsH (by positivity))
          (div_nonneg hτ (norm_nonneg r_j))
    _ = 1 / (3 * (m : ℝ)) * (H_i.minSingularValue / ‖r_j‖) * τ := by ring

/-- **Overestimate restart guarantee**: restarting `(x₀, s) ↦ (x₁, H_i.minSingularValue)` when
`0 < H_i.minSingularValue < s` gives `0 < s' < s` and guarantees residual `≤ τ` when the next cycle
satisfies singular-value stability `H_i.minSingularValue ≤ H'.minSingularValue`. -/
theorem IsInexactSquareArnoldi.overestimate_restart_safeguard {A : Matrix I I 𝕜} {i i' m' : ℕ}
    (hi'm' : i' ≤ m') (x₀ : EuclideanSpace 𝕜 I) (V_i : Matrix I (Fin (i + 1)) 𝕜)
    (H_i : Matrix (Fin (i + 1)) (Fin i) 𝕜) (β : 𝕜) {s : ℝ}
    (hσ₁ : 0 < H_i.minSingularValue) (hover : H_i.minSingularValue < s)
    {F' : Matrix I (Fin i') 𝕜} {V' : Matrix I (Fin (i' + 1)) 𝕜}
    {H' : Matrix (Fin (i' + 1)) (Fin i') 𝕜} (h' : A.IsInexactSquareArnoldi F' V' H')
    {b e₀' : EuclideanSpace 𝕜 I} {β' : 𝕜}
    (hres₀' : (b - A.toEuclideanLin (fgmresUpdate x₀ V_i.firstCols H_i β)) - e₀' =
      β' • V'.toEuclideanLin (EuclideanSpace.single 0 1))
    {τ : ℝ} (he₀' : ‖e₀'‖ ≤ τ / 3)
    (hf' : ∀ j : Fin i', gmresEstResidual (H'.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le))
      (Fin.castLE j.isLt.le)) β' ≠ 0 → ‖WithLp.toLp 2 (fun r ↦ F' r j)‖ ≤
        (H_i.minSingularValue / (3 * (m' : ℝ))) * (τ / ‖gmresEstResidual (H'.submatrix
          (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β'‖))
    (hend' : ‖gmresEstResidual H' β'‖ ≤ τ / 3)
    (hstab : H_i.minSingularValue ≤ H'.minSingularValue) :
    let x₁ := fgmresUpdate x₀ V_i.firstCols H_i β
    let s' := H_i.minSingularValue
    0 < s' ∧ s' < s ∧ ‖A.linearResidual b (fgmresUpdate x₁ V'.firstCols H' β')‖ ≤ τ :=
  ⟨hσ₁, hover, h'.norm_linearResidual_le_of_safeguard hi'm' hres₀' hσ₁ hstab he₀' hf' hend'⟩
end AdaptiveInexactGMRES

/-! ### 6. Non-vacuity, sharpness, static-tolerance failure, and overestimate witnesses -/

section AlgebraicWitnesses
variable {R : Type*} [Semiring R] [StarRing R]

/-- Concrete `[Nontrivial]` separation witnesses for `Matrix.IsInexactSquareArnoldi` on `Fin 2`. -/
theorem exists_isInexactSquareArnoldi_and_not_fin_two [Nontrivial R] :
    (∃ (A : Matrix (Fin 2) (Fin 2) R) (F : Matrix (Fin 2) (Fin 1) R)
      (V : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R),
      F ≠ 0 ∧ A.IsInexactSquareArnoldi F V H) ∧
      ∃ (A : Matrix (Fin 2) (Fin 2) R) (F : Matrix (Fin 2) (Fin 1) R)
        (V : Matrix (Fin 2) (Fin 2) R) (H : Matrix (Fin 2) (Fin 1) R),
        ¬ A.IsInexactSquareArnoldi F V H := by
  let F : Matrix (Fin 2) (Fin 1) R := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let H : Matrix (Fin 2) (Fin 1) R := Matrix.of fun _ _ ↦ 1
  have hFne : F ≠ 0 := fun h0 ↦ by
    have h10 : F 1 0 = 0 := congr_fun (congr_fun h0 1) 0; simp [F] at h10
  refine ⟨⟨1, F, 1, H, hFne, isUnitaryCols_one, isRectUpperHessenberg_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> omega, ?_⟩, ⟨1, 0, 1, 0, fun h ↦ ?_⟩⟩
  · rw [Matrix.one_mul, Matrix.one_mul]; ext i j; fin_cases j; fin_cases i
    · simp [F, H, firstCols_apply]; rfl
    · simp [F, H, firstCols_apply]
  · have h00 := congr_fun (congr_fun h.2.2 (0 : Fin 2)) (0 : Fin 1)
    rw [add_zero, Matrix.one_mul, Matrix.mul_zero, firstCols_apply, Matrix.zero_apply] at h00
    exact one_ne_zero ((Matrix.one_apply_eq (0 : Fin 2)).symm.trans h00)
end AlgebraicWitnesses

section RealWitnesses

private lemma isRectUpperHessenberg_e0_col :
    (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega

private lemma minSingularValue_e0_col :
    (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ).minSingularValue = 1 := by
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hnorm_eq (y : EuclideanSpace ℝ (Fin 1)) : ‖H.toEuclideanLin y‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [H, toLpLin_apply, dotProduct]
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u, EuclideanSpace.single, PiLp.norm_single]
  have hle : H.minSingularValue ≤ 1 := by
    have hm := H.minSingularValue_mul_norm_le u; rwa [hnorm_eq u, hu, mul_one] at hm
  have hge : 1 ≤ H.minSingularValue := by
    rw [minSingularValue_def, Fintype.card_fin, Nat.sub_self, ← l2_opNorm_eq_singularValues_zero]
    have hm := H.l2_opNorm_mulVec u
    have heq : WithLp.toLp 2 (H *ᵥ u.ofLp) = H.toEuclideanLin u := rfl
    change ‖WithLp.toLp 2 (H *ᵥ u.ofLp)‖ ≤ ‖H‖ * ‖u‖ at hm
    rwa [heq, hnorm_eq u, hu, mul_one] at hm
  exact le_antisymm hle hge

private lemma fgmresCoeff_and_gmresEstResidual_e0_col (β : ℝ) :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    fgmresCoeff H β = WithLp.toLp 2 ![β] ∧ gmresEstResidual H β = 0 := by
  intro H
  let rhs : EuclideanSpace ℝ (Fin 2) := β • EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![β]
  have hHy : H.toEuclideanLin y = rhs := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [H, y, rhs, toLpLin_apply, EuclideanSpace.single]
  have hinj : Function.Injective H.toEuclideanLin :=
    (H.minSingularValue_pos_iff.mp (by rw [minSingularValue_e0_col]; norm_num)).2
  have hls := isLeastSquaresSol_fgmresCoeff H β y
  rw [hHy, sub_self, norm_zero] at hls
  have hH_coeff : H.toEuclideanLin (fgmresCoeff H β) = rhs :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hls (norm_nonneg _)))
  exact ⟨hinj (hH_coeff.trans hHy.symm), by rw [gmresEstResidual_def, hH_coeff, sub_self]⟩

/-- **Rank-deficient `3 × 2` upper-Hessenberg sharpness witness**:
`H₂ = Matrix.of ![![1, 1], ![0, 0], ![0, 0]]` has `H₂.minSingularValue = 0`,
`0 < H₂.minPosSingularValue`, `gmresEstResidual H₁ 1 = 0`, and `‖fgmresCoeff H₂ 1 1‖ = 1 / 2`. -/
theorem exists_isRectUpperHessenberg_minSingularValue_zero :
    let H₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0], ![0, 0]]
    let H₁ : Matrix (Fin 2) (Fin 1) ℝ :=
      H₂.submatrix (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE (by decide : 1 ≤ 2))
    H₂.IsRectUpperHessenberg ∧ H₂.minSingularValue = 0 ∧ 0 < H₂.minPosSingularValue ∧
      gmresEstResidual H₁ 1 = 0 ∧ ‖fgmresCoeff H₂ 1 1‖ = 1 / 2 ∧
      ‖gmresEstResidual H₁ 1‖ < H₂.minPosSingularValue * ‖fgmresCoeff H₂ 1 1‖ := by
  intro H₂ H₁
  have hH₂ : H₂.IsRectUpperHessenberg := by
    rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [H₂]
  have hσ₀ : H₂.minSingularValue = 0 := by
    refine le_antisymm ?_ H₂.minSingularValue_nonneg
    by_contra hpos; push Not at hpos
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hw0 : H₂.toEuclideanLin w = H₂.toEuclideanLin 0 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [H₂, w, toLpLin_apply]
    have hw_eq := congr_fun (congr_arg WithLp.ofLp ((H₂.minSingularValue_pos_iff.mp hpos).2 hw0)) 0
    simp [w] at hw_eq
  have hσ_pos : 0 < H₂.minPosSingularValue := minPosSingularValue_pos_iff.mpr fun h0 ↦ by
    simpa [H₂] using congr_fun (congr_fun h0 0) 0
  have hH₁_eq : H₁ = Matrix.of ![![1], ![0]] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hr₁ : gmresEstResidual H₁ 1 = 0 := by
    rw [hH₁_eq]; exact (fgmresCoeff_and_gmresEstResidual_e0_col 1).2
  have hcoeff : fgmresCoeff H₂ 1 = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    let rhs : EuclideanSpace ℝ (Fin 3) := (1 : ℝ) • EuclideanSpace.single 0 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    have hy₀_sol : H₂.toEuclideanLin y₀ = rhs := by
      apply WithLp.ofLp_injective 2; ext i
      (fin_cases i <;> simp [H₂, y₀, rhs, toLpLin_apply, EuclideanSpace.single]); norm_num
    have hy₀_min : ∀ y : EuclideanSpace ℝ (Fin 2), H₂.IsLeastSquaresSol rhs y → ‖y₀‖ ≤ ‖y‖ := by
      intro y hy
      have h0 := congr_fun (isLeastSquaresSol_iff_normal_mulVec.mp hy) 0
      have hsum : y.ofLp 0 + y.ofLp 1 = 1 := by
        simpa [H₂, rhs, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
          EuclideanSpace.single] using h0
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Real.norm_eq_abs, sq_abs]
      change (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 ≤ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2
      nlinarith [sq_nonneg (y.ofLp 0 - 1 / 2)]
    rw [fgmresCoeff_def]
    exact (existsUnique_isLeastSquaresSol_norm_eq H₂ rhs).unique
      ⟨isLeastSquaresSol_pinv H₂ rhs, fun y hy ↦ norm_pinv_toEuclideanLin_le hy⟩
      ⟨isLeastSquaresSol_of_toEuclideanLin_eq hy₀_sol, hy₀_min⟩
  have hnorm_c : ‖fgmresCoeff H₂ 1 1‖ = 1 / 2 := by
    rw [hcoeff]; change ‖(1 / 2 : ℝ)‖ = 1 / 2; norm_num
  refine ⟨hH₂, hσ₀, hσ_pos, hr₁, hnorm_c, ?_⟩; rw [hr₁, norm_zero, hnorm_c]; positivity

/-- **Static-tolerance (`τ / 10`) failure witness on `Fin 2` over `ℝ`**. -/
theorem exists_isInexactSquareArnoldi_static_tol_gt_fin_two {τ : ℝ} (hτ : 0 < τ) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ)
      (b x₀ : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      A.IsInexactSquareArnoldi F V H ∧
        (b - A.toEuclideanLin x₀) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ≤ τ / 10 ∧ ‖gmresEstResidual H β‖ = 0 ∧
        ‖gmresEstResidual H β‖ ≤ τ ∧
        τ < ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 - τ / 10, 1]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![τ / 10], ![0]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let β : ℝ := 20
  let b : EuclideanSpace ℝ (Fin 2) := β • EuclideanSpace.single 0 1
  have hinex : A.IsInexactSquareArnoldi F V H := by
    refine ⟨isUnitaryCols_one, isRectUpperHessenberg_e0_col, ?_⟩
    dsimp only [V]; rw [mul_firstCols, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases j; fin_cases i <;> simp [A, F, H, firstCols_apply]
  have hres₀ : (b - A.toEuclideanLin 0) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simp [b, V]
  have hf_norm : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ≤ τ / 10 := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ^ 2 = (τ / 10) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [F, abs_of_pos hτ]
    exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq)
  obtain ⟨hcoeff, hest⟩ := fgmresCoeff_and_gmresEstResidual_e0_col β
  have htrue : ‖A.linearResidual b (fgmresUpdate 0 V.firstCols H β)‖ = 2 * τ := by
    rw [hinex.linearResidual_fgmresUpdate_eq hres₀, hest, map_zero, zero_add, zero_add, hcoeff]
    have hFvec : F.toEuclideanLin (WithLp.toLp 2 ![β]) = (2 * τ) • EuclideanSpace.single 0 1 := by
      apply WithLp.ofLp_injective 2; ext i
      (fin_cases i <;> simp [F, β, toLpLin_apply, EuclideanSpace.single]); ring
    rw [hFvec, norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one]
  refine ⟨A, F, V, H, b, 0, β, hinex, hres₀, hf_norm, by rw [hest, norm_zero],
    by rw [hest, norm_zero]; exact hτ.le, ?_⟩
  rw [htrue]; linarith

/-- **Overestimate failure witness on `Fin 2` over `ℝ`** (`0 < H.minSingularValue < s`). -/
theorem exists_isInexactSquareArnoldi_overestimate_gt_fin_two {τ : ℝ} (hτ : 0 < τ) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ)
      (b x₀ e₀ : EuclideanSpace ℝ (Fin 2)) (β s : ℝ),
      let H₀ := H.submatrix (Fin.castLE (by decide : 1 ≤ 2)) (Fin.castLE (by decide : 0 ≤ 1))
      A.IsInexactSquareArnoldi F V H ∧
        (b - A.toEuclideanLin x₀) - e₀ = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        0 < H.minSingularValue ∧ H.minSingularValue < s ∧ ‖e₀‖ ≤ τ / 3 ∧
        ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ≤ (s / 3) * (τ / ‖gmresEstResidual H₀ β‖) ∧
        ‖gmresEstResidual H β‖ ≤ τ / 3 ∧
        τ < ‖A.linearResidual b (fgmresUpdate x₀ V.firstCols H β)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 - 2 * τ, 1]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2 * τ], ![0]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let b : EuclideanSpace ℝ (Fin 2) := (1 : ℝ) • EuclideanSpace.single 0 1
  let s : ℝ := 6
  have hinex : A.IsInexactSquareArnoldi F V H := by
    refine ⟨isUnitaryCols_one, isRectUpperHessenberg_e0_col, ?_⟩
    dsimp only [V]; rw [mul_firstCols, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases j; fin_cases i <;> simp [A, F, H, firstCols_apply]
  have hres₀ : (b - A.toEuclideanLin 0) - 0 =
      (1 : ℝ) • V.toEuclideanLin (EuclideanSpace.single 0 1) := by simp [b, V]
  have hσ : H.minSingularValue = 1 := minSingularValue_e0_col
  have hf_norm : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ = 2 * τ := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ^ 2 = (2 * τ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [F, abs_of_pos hτ]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  obtain ⟨hcoeff, hest⟩ := fgmresCoeff_and_gmresEstResidual_e0_col 1
  have htrue : ‖A.linearResidual b (fgmresUpdate 0 V.firstCols H 1)‖ = 2 * τ := by
    rw [hinex.linearResidual_fgmresUpdate_eq hres₀, hest, map_zero, zero_add, zero_add, hcoeff]
    have hFvec : F.toEuclideanLin (WithLp.toLp 2 ![1]) = (2 * τ) • EuclideanSpace.single 0 1 := by
      apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [F, toLpLin_apply, EuclideanSpace.single]
    rw [hFvec, norm_smul, Real.norm_of_nonneg (by positivity), EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one]
  refine ⟨A, F, V, H, b, 0, 0, 1, s, hinex, hres₀, by rw [hσ]; norm_num,
    by rw [hσ]; norm_num [s], by rw [norm_zero]; positivity, ?_,
    by rw [hest, norm_zero]; positivity, ?_⟩
  · rw [norm_gmresEstResidual_zero_steps, norm_one, hf_norm]; norm_num [s]
  · rw [htrue]; linarith
end RealWitnesses

end Matrix
