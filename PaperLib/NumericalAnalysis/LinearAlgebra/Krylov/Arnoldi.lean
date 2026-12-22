module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Constructive Modified Gram–Schmidt Arnoldi Iteration and Unreduced Hessenberg Eigenvectors

Reusable numerical linear algebra infrastructure for the sequential Modified Gram–Schmidt (MGS)
orthogonalization sweep on general inner product spaces, the constructive MGS Arnoldi iteration on
`EuclideanSpace 𝕜 I`, and eigenvector nonvanishing for unreduced upper-Hessenberg matrices:

1. **Sequential Modified Gram–Schmidt Sweep (`InnerProductSpace.mgsRes`,
   `InnerProductSpace.mgsCoeff`, `InnerProductSpace.mgsFinalRes`)**: finite sequential sweep of a
   target vector `w : E` against `q : Fin j → E`, prefix restriction recurrences, exact linear
   expansion `w = ∑ i, mgsCoeff 𝕜 q w i • q i + mgsFinalRes 𝕜 q w`, coincidence with classical
   Gram–Schmidt inner products `⟨q i, w⟩` under pairwise orthogonality, and residual orthogonality
   together with the exact Pythagorean identity under `Orthonormal 𝕜 q`.
2. **Constructive MGS Arnoldi Iteration (`Matrix.arnoldiVec`, `Matrix.arnoldiColCoeff`,
   `Matrix.arnoldiRes`, `Matrix.arnoldiSubdiag`, `Matrix.arnoldiQ`, `Matrix.arnoldiH`)**: iterative
   Krylov basis and upper-Hessenberg compression matrices, leading-block recurrence for
   `arnoldiH A v (j + 1)`, unconditional upper-Hessenberg structure and step decomposition, the
   four-way non-breakdown equivalence (Krylov `finrank`, Krylov iterate linear independence, and
   nonvanishing/positivity of prior subdiagonal norms), exact coincidence with
   `InnerProductSpace.gramSchmidtNormed`, column orthonormality and Krylov span identities,
   realization of `Matrix.IsArnoldiDecomp`, and the continuation versus invariant-subspace breakdown
   dichotomy (Saad 2011, Section 6.2).
3. **Unreduced Upper-Hessenberg Eigenvectors (`Matrix.IsUpperHessenberg.eigenvector_last_ne_zero`,
   `Matrix.arnoldiH_eigenvector_last_ne_zero`)**: over any field `K`, every nonzero eigenvector of
   an unreduced `j × j` upper-Hessenberg matrix has a nonzero final `(j - 1)`-th coordinate, with
   concrete `Fin 2` and `Fin 3` continuation, invariant-breakdown, and reducibility-sharpness
   witnesses.

## Main declarations

- `InnerProductSpace.mgsRes`, `InnerProductSpace.mgsCoeff`, `InnerProductSpace.mgsFinalRes`,
  `InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes`,
  `InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal`,
  `InnerProductSpace.inner_mgsFinalRes_eq_zero`,
  `InnerProductSpace.norm_sq_eq_sum_norm_mgsCoeff_sq_add_norm_mgsFinalRes_sq`.
- `Matrix.arnoldiVec`, `Matrix.arnoldiColCoeff`, `Matrix.arnoldiRes`, `Matrix.arnoldiSubdiag`,
  `Matrix.arnoldiQ`, `Matrix.arnoldiH`, `Matrix.arnoldiH_succ`,
  `Matrix.isUpperHessenberg_arnoldiH`, `Matrix.mul_arnoldiQ_eq`.
- `Matrix.arnoldi_nonbreakdown_tfae`, `Matrix.finrank_krylovSubspace_eq_iff_linearIndependent`,
  `Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero`,
  `Matrix.finrank_krylovSubspace_eq_iff_arnoldiSubdiag_pos`,
  `Matrix.linearIndependent_krylov_iff_arnoldiSubdiag_ne_zero`.
- `Matrix.orthonormal_arnoldiVec`, `Matrix.conjTranspose_arnoldiQ_mul_self`,
  `Matrix.span_arnoldiVec_eq_krylovSubspace`, `Matrix.span_col_arnoldiQ_eq_krylovSubspace`,
  `Matrix.arnoldiVec_eq_gramSchmidtNormed`, `Matrix.arnoldiSubdiag_pos_of_lt`,
  `Matrix.isArnoldiDecomp_arnoldi`, `Matrix.conjTranspose_arnoldiQ_mul_mul`.
- `Matrix.arnoldiSubdiag_pos_of_krylovSubspace_lt`,
  `Matrix.norm_arnoldiVec_eq_one_of_krylovSubspace_lt`,
  `Matrix.orthonormal_arnoldiVec_succ_of_krylovSubspace_lt`, `Matrix.arnoldi_breakdown_tfae`,
  `Matrix.krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero`,
  `Matrix.krylovSubspace_succ_eq_self_iff_arnoldiRes_eq_zero`,
  `Matrix.krylovSubspace_succ_eq_self_iff_mul_arnoldiQ_eq`,
  `Matrix.arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq`, `Matrix.arnoldi_step_dichotomy`.
- `Matrix.IsUpperHessenberg.eigenvector_last_ne_zero`, `Matrix.arnoldiH_eigenvector_last_ne_zero`,
  `Matrix.exists_arnoldi_continuation_and_breakdown_fin_two`,
  `Matrix.exists_isUpperHessenberg_eigenvector_last_eq_zero_fin_three`.

## References

* Patrick Sonnentag, Fabian Michel, Markus Siegle, *The Arnoldi Aggregation for Approximate
  Transient Distributions of Markov Chains*, arXiv:2508.02078 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open scoped Matrix

/-! ### 1. Sequential Modified Gram–Schmidt Orthogonalization Sweep -/

namespace InnerProductSpace

section MGS
variable (𝕜 : Type*) [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Intermediate residuals $r_0, \dots, r_j \in E$ of the sequential Modified Gram–Schmidt sweep of
$w \in E$ against a finite tuple $q : \mathrm{Fin}\,j \to E$, defined by $r_0 = w$ and
$r_{i+1} = r_i - \langle q_i, r_i \rangle q_i$. -/
def mgsRes {j : ℕ} (q : Fin j → E) (w : E) : Fin (j + 1) → E :=
  Fin.induction w fun i r ↦ r - inner 𝕜 (q i) r • q i

/-- Definitional expansion of `InnerProductSpace.mgsRes`. -/
theorem mgsRes_def {j : ℕ} (q : Fin j → E) (w : E) :
    mgsRes 𝕜 q w = Fin.induction w fun i r ↦ r - inner 𝕜 (q i) r • q i := by rfl

/-- Initial Modified Gram–Schmidt residual: $r_0 = w$. -/
@[simp, grind =] theorem mgsRes_zero {j : ℕ} (q : Fin j → E) (w : E) : mgsRes 𝕜 q w 0 = w :=
  Fin.induction_zero _ _

/-- Projection coefficients $h_i = \langle q_i, r_i \rangle$ produced during the sequential
Modified Gram–Schmidt sweep of $w$ against $q : \mathrm{Fin}\,j \to E$. -/
def mgsCoeff {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) : 𝕜 :=
  inner 𝕜 (q i) (mgsRes 𝕜 q w i.castSucc)

/-- Definitional expansion of `InnerProductSpace.mgsCoeff`. -/
theorem mgsCoeff_def {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) :
    mgsCoeff 𝕜 q w i = inner 𝕜 (q i) (mgsRes 𝕜 q w i.castSucc) := by rfl

/-- Stepwise Modified Gram–Schmidt residual update $r_{i+1} = r_i - h_i q_i$. -/
@[simp, grind =] theorem mgsRes_succ {j : ℕ} (q : Fin j → E) (w : E) (i : Fin j) :
    mgsRes 𝕜 q w i.succ = mgsRes 𝕜 q w i.castSucc - mgsCoeff 𝕜 q w i • q i :=
  Fin.induction_succ _ _ i

/-- Final post-sweep residual $r_j \in E$ after orthogonalizing $w$ against $q_0, \dots, q_{j-1}$
via Modified Gram–Schmidt. -/
def mgsFinalRes {j : ℕ} (q : Fin j → E) (w : E) : E :=
  mgsRes 𝕜 q w (Fin.last j)

/-- Definitional expansion of `InnerProductSpace.mgsFinalRes`. -/
theorem mgsFinalRes_def {j : ℕ} (q : Fin j → E) (w : E) :
    mgsFinalRes 𝕜 q w = mgsRes 𝕜 q w (Fin.last j) := by rfl

/-- Against an empty family `Fin 0 → E`, `mgsFinalRes` leaves `w` unchanged. -/
@[simp, grind =] theorem mgsFinalRes_zero_length (q : Fin 0 → E) (w : E) :
    mgsFinalRes 𝕜 q w = w :=
  mgsRes_zero 𝕜 q w

/-- Prefix invariance of `mgsRes`: sweeping against the leading $j$ vectors $q \circ
\mathrm{castSucc}$ matches the first $j + 1$ intermediate residuals of sweeping against $q$. -/
theorem mgsRes_comp_castSucc {j : ℕ} (q : Fin (j + 1) → E) (w : E) (k : Fin (j + 1)) :
    mgsRes 𝕜 (q ∘ Fin.castSucc) w k = mgsRes 𝕜 q w k.castSucc := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [mgsRes_succ, mgsCoeff_def, ih, ← Fin.succ_castSucc, mgsRes_succ, mgsCoeff_def]
    rfl

/-- Prefix invariance of `mgsCoeff` on the leading $j$ indices. -/
@[simp, grind =] theorem mgsCoeff_castSucc {j : ℕ} (q : Fin (j + 1) → E) (w : E) (i : Fin j) :
    mgsCoeff 𝕜 q w i.castSucc = mgsCoeff 𝕜 (q ∘ Fin.castSucc) w i := by
  rw [mgsCoeff_def, ← mgsRes_comp_castSucc, mgsCoeff_def]
  rfl

/-- The final coefficient $h_j$ of a $(j + 1)$-vector MGS sweep is the inner product of $q_j$ with
the $j$-step final residual. -/
theorem mgsCoeff_last {j : ℕ} (q : Fin (j + 1) → E) (w : E) :
    mgsCoeff 𝕜 q w (Fin.last j) =
      inner 𝕜 (q (Fin.last j)) (mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w) := by
  rw [mgsCoeff_def, ← mgsRes_comp_castSucc, mgsFinalRes_def]

/-- Recurrence relating the $(j + 1)$-vector MGS final residual to the $j$-vector MGS final
residual. -/
theorem mgsFinalRes_succ {j : ℕ} (q : Fin (j + 1) → E) (w : E) :
    mgsFinalRes 𝕜 q w =
      mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w - mgsCoeff 𝕜 q w (Fin.last j) • q (Fin.last j) := by
  rw [mgsFinalRes_def, ← Fin.succ_last, mgsRes_succ, ← mgsRes_comp_castSucc, mgsFinalRes_def]

/-- Exact linear expansion of $w$ into its Modified Gram–Schmidt components and final residual:
$w = \sum_{i < j} h_i q_i + r_j$. -/
theorem eq_sum_mgsCoeff_smul_add_mgsFinalRes {j : ℕ} (q : Fin j → E) (w : E) :
    w = ∑ i : Fin j, mgsCoeff 𝕜 q w i • q i + mgsFinalRes 𝕜 q w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, mgsFinalRes_succ]
    simp only [mgsCoeff_castSucc]
    have hprev := ih (q ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hprev
    calc
      w = (∑ i : Fin j, mgsCoeff 𝕜 (q ∘ Fin.castSucc) w i • q i.castSucc) +
            mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w := hprev
      _ = (∑ i : Fin j, mgsCoeff 𝕜 (q ∘ Fin.castSucc) w i • q i.castSucc +
            mgsCoeff 𝕜 q w (Fin.last j) • q (Fin.last j)) +
            (mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w -
              mgsCoeff 𝕜 q w (Fin.last j) • q (Fin.last j)) := by abel

/-- Subtractive form of the Modified Gram–Schmidt expansion:
$r_j = w - \sum_{i < j} h_i q_i$. -/
theorem mgsFinalRes_eq_sub_sum {j : ℕ} (q : Fin j → E) (w : E) :
    mgsFinalRes 𝕜 q w = w - ∑ i : Fin j, mgsCoeff 𝕜 q w i • q i := by
  rw [eq_sub_iff_add_eq', ← eq_sum_mgsCoeff_smul_add_mgsFinalRes]

variable {𝕜}

/-- Exact arithmetic equivalence of Modified Gram–Schmidt and Classical Gram–Schmidt coefficients
whenever the vectors $q_0, \dots, q_{j-1}$ are pairwise orthogonal: $h_i = \langle q_i, w \rangle$
for every $i < j$. -/
theorem mgsCoeff_eq_inner_of_pairwise_orthogonal {j : ℕ} {q : Fin j → E}
    (hq : Pairwise fun a b ↦ inner 𝕜 (q a) (q b) = 0) (w : E) (i : Fin j) :
    mgsCoeff 𝕜 q w i = inner 𝕜 (q i) w := by
  induction j with
  | zero => exact i.elim0
  | succ j ih =>
    have hq' :
        Pairwise fun a b : Fin j ↦ inner 𝕜 ((q ∘ Fin.castSucc) a) ((q ∘ Fin.castSucc) b) = 0 :=
      fun _ _ hab ↦ hq ((Fin.castSucc_injective j).ne hab)
    cases i using Fin.lastCases with
    | cast s =>
      rw [mgsCoeff_castSucc, ih hq' s]
      rfl
    | last =>
      rw [mgsCoeff_last, mgsFinalRes_eq_sub_sum, inner_sub_right, inner_sum]
      suffices ∑ s : Fin j, inner 𝕜 (q (Fin.last j))
          (mgsCoeff 𝕜 (q ∘ Fin.castSucc) w s • (q ∘ Fin.castSucc) s) = 0 by
        rw [this, sub_zero]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [inner_smul_right, hq (Fin.castSucc_lt_last s).ne', mul_zero]

/-- Under `Orthonormal 𝕜 q`, the final Modified Gram–Schmidt residual is orthogonal to every
basis vector $q_i$. -/
theorem inner_mgsFinalRes_eq_zero {j : ℕ} {q : Fin j → E} (hq : Orthonormal 𝕜 q) (w : E)
    (i : Fin j) : inner 𝕜 (q i) (mgsFinalRes 𝕜 q w) = 0 := by
  rw [mgsFinalRes_eq_sub_sum, inner_sub_right, hq.inner_right_fintype,
    mgsCoeff_eq_inner_of_pairwise_orthogonal hq.2 w i, sub_self]

/-- Exact Pythagorean norm decomposition for Modified Gram–Schmidt against an orthonormal tuple:
$\|w\|^2 = \sum_{i < j} \|h_i\|^2 + \|r_j\|^2$. -/
theorem norm_sq_eq_sum_norm_mgsCoeff_sq_add_norm_mgsFinalRes_sq {j : ℕ} {q : Fin j → E}
    (hq : Orthonormal 𝕜 q) (w : E) :
    ‖w‖ ^ 2 = (∑ i : Fin j, ‖mgsCoeff 𝕜 q w i‖ ^ 2) + ‖mgsFinalRes 𝕜 q w‖ ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hq' : Orthonormal 𝕜 (q ∘ Fin.castSucc) :=
      hq.comp _ (Fin.castSucc_injective j)
    rw [ih hq', Fin.sum_univ_castSucc]
    simp only [mgsCoeff_castSucc]
    suffices ‖mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w‖ ^ 2 =
        ‖mgsCoeff 𝕜 q w (Fin.last j)‖ ^ 2 + ‖mgsFinalRes 𝕜 q w‖ ^ 2 by
      linarith
    set rPrev := mgsFinalRes 𝕜 (q ∘ Fin.castSucc) w
    set c := mgsCoeff 𝕜 q w (Fin.last j)
    set qLast := q (Fin.last j)
    have hsplit : rPrev = c • qLast + mgsFinalRes 𝕜 q w := by
      rw [mgsFinalRes_succ, add_sub_cancel]
    have horth : inner 𝕜 (c • qLast) (mgsFinalRes 𝕜 q w) = 0 := by
      rw [inner_smul_left, inner_mgsFinalRes_eq_zero hq w (Fin.last j), mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • qLast)
      (mgsFinalRes 𝕜 q w) horth
    rw [← hsplit] at hpyth
    have hnorm : ‖c • qLast‖ = ‖c‖ := by rw [norm_smul, hq.1 (Fin.last j), mul_one]
    simp only [sq, hpyth, hnorm]

end MGS

end InnerProductSpace

/-! ### 2. Constructive Modified Gram–Schmidt Arnoldi Iteration on `EuclideanSpace 𝕜 I` -/

namespace Matrix

section ArnoldiMGS
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Constructive Modified Gram–Schmidt Arnoldi vector sequence $(q_r)_{r \in \mathbb{N}}$ generated
by $A \in M_{I \times I}(\mathbb{K})$ and $v \in \ell^2(I, \mathbb{K})$, starting from
$q_0 = \|v\|^{-1} v$ and updating $q_{r+1} = \|r_r\|^{-1} r_r$ from the MGS residual $r_r$ of
$A q_r$ against $(q_0, \dots, q_r)$. -/
noncomputable def arnoldiVec (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖v‖ : 𝕜)⁻¹ • v
  | r + 1 =>
    let res := InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (r + 1) ↦ arnoldiVec A v s)
      (A.toEuclideanLin (arnoldiVec A v r))
    (‖res‖ : 𝕜)⁻¹ • res
termination_by k => k
decreasing_by all_goals omega

/-- Modified Gram–Schmidt projection column $h_{\bullet, r} \in \mathbb{K}^{r+1}$ at Arnoldi step
$r$, orthogonalizing $A q_r$ against $(q_0, \dots, q_r)$. -/
noncomputable def arnoldiColCoeff (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    Fin (r + 1) → 𝕜 :=
  InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (r + 1) ↦ arnoldiVec A v s)
    (A.toEuclideanLin (arnoldiVec A v r))

/-- Definitional expansion of `Matrix.arnoldiColCoeff`. -/
theorem arnoldiColCoeff_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    arnoldiColCoeff A v r =
      InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (r + 1) ↦ arnoldiVec A v s)
        (A.toEuclideanLin (arnoldiVec A v r)) := by rfl

@[simp, grind =] theorem arnoldiColCoeff_apply (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ)
    (s : Fin (r + 1)) :
    arnoldiColCoeff A v r s =
      InnerProductSpace.mgsCoeff 𝕜 (fun t : Fin (r + 1) ↦ arnoldiVec A v t)
        (A.toEuclideanLin (arnoldiVec A v r)) s := by rfl

/-- Unnormalized Modified Gram–Schmidt Arnoldi residual $r_r \in \ell^2(I, \mathbb{K})$ at step
$r$. -/
noncomputable def arnoldiRes (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    EuclideanSpace 𝕜 I :=
  InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (r + 1) ↦ arnoldiVec A v s)
    (A.toEuclideanLin (arnoldiVec A v r))

/-- Definitional expansion of `Matrix.arnoldiRes`. -/
theorem arnoldiRes_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    arnoldiRes A v r =
      InnerProductSpace.mgsFinalRes 𝕜 (fun s : Fin (r + 1) ↦ arnoldiVec A v s)
        (A.toEuclideanLin (arnoldiVec A v r)) := by rfl

/-- Subdiagonal norm $h_{r+1, r} = \|r_r\| \in \mathbb{R}$ produced at Arnoldi step $r$. -/
noncomputable def arnoldiSubdiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) : ℝ :=
  ‖arnoldiRes A v r‖

/-- Definitional expansion of `Matrix.arnoldiSubdiag`. -/
theorem arnoldiSubdiag_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    arnoldiSubdiag A v r = ‖arnoldiRes A v r‖ := by rfl

/-- Every Arnoldi subdiagonal entry is nonnegative. -/
theorem arnoldiSubdiag_nonneg (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    0 ≤ arnoldiSubdiag A v r := norm_nonneg _

/-- `arnoldiSubdiag A v r` vanishes if and only if `arnoldiRes A v r = 0`. -/
theorem arnoldiSubdiag_eq_zero_iff {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {r : ℕ} :
    arnoldiSubdiag A v r = 0 ↔ arnoldiRes A v r = 0 := norm_eq_zero

/-- Initial Arnoldi vector $q_0 = \|v\|^{-1} v$. -/
@[simp, grind =] theorem arnoldiVec_zero (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    arnoldiVec A v 0 = (‖v‖ : 𝕜)⁻¹ • v := by
  rw [arnoldiVec]

/-- Stepwise Arnoldi vector recurrence $q_{r+1} = h_{r+1, r}^{-1} r_r$. -/
@[simp, grind =] theorem arnoldiVec_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    arnoldiVec A v (r + 1) = (arnoldiSubdiag A v r : 𝕜)⁻¹ • arnoldiRes A v r := by
  rw [arnoldiVec]
  rfl

/-- Matrix $Q_j \in M_{I \times j}(\mathbb{K})$ whose columns are the first $j$ Arnoldi vectors
$q_0, \dots, q_{j-1}$. -/
noncomputable def arnoldiQ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Matrix I (Fin j) 𝕜 :=
  Matrix.of fun i r ↦ (arnoldiVec A v r).ofLp i

/-- Definitional expansion of `Matrix.arnoldiQ`. -/
theorem arnoldiQ_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    arnoldiQ A v j = Matrix.of fun (i : I) (r : Fin j) ↦ (arnoldiVec A v r).ofLp i := by rfl

@[simp, grind =] theorem arnoldiQ_apply (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (i : I) (r : Fin j) : arnoldiQ A v j i r = (arnoldiVec A v r).ofLp i := by rfl

/-- Prefix column restriction of `Matrix.arnoldiQ`. -/
@[grind =] theorem arnoldiQ_castSucc (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (i : I) (r : Fin j) : arnoldiQ A v (j + 1) i r.castSucc = arnoldiQ A v j i r := by rfl

/-- Final column evaluation of `Matrix.arnoldiQ`. -/
@[grind =] theorem arnoldiQ_last (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (i : I) : arnoldiQ A v (j + 1) i (Fin.last j) = (arnoldiVec A v j).ofLp i := by rfl

/-- Square upper-Hessenberg compression matrix $H_j \in M_{j \times j}(\mathbb{K})$ generated by
$j$ steps of Modified Gram–Schmidt Arnoldi orthogonalization. -/
noncomputable def arnoldiH (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Matrix (Fin j) (Fin j) 𝕜 :=
  Matrix.of fun s c ↦
    if h : (s : ℕ) ≤ (c : ℕ) then arnoldiColCoeff A v c ⟨s, Nat.lt_succ_of_le h⟩
    else if (s : ℕ) = (c : ℕ) + 1 then (arnoldiSubdiag A v c : 𝕜)
    else 0

/-- Definitional expansion of `Matrix.arnoldiH`. -/
theorem arnoldiH_def (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    arnoldiH A v j = Matrix.of fun (s c : Fin j) ↦
      if h : (s : ℕ) ≤ (c : ℕ) then arnoldiColCoeff A v c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (arnoldiSubdiag A v c : 𝕜)
      else 0 := by rfl

theorem arnoldiH_apply (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) (s c : Fin j) :
    arnoldiH A v j s c =
      if h : (s : ℕ) ≤ (c : ℕ) then arnoldiColCoeff A v c ⟨s, Nat.lt_succ_of_le h⟩
      else if (s : ℕ) = (c : ℕ) + 1 then (arnoldiSubdiag A v c : 𝕜)
      else 0 := by rfl

theorem arnoldiH_apply_of_le (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {j : ℕ} {s c : Fin j}
    (h : (s : ℕ) ≤ (c : ℕ)) :
    arnoldiH A v j s c = arnoldiColCoeff A v c ⟨s, Nat.lt_succ_of_le h⟩ := by
  simp [arnoldiH_apply, h]

@[simp, grind =] theorem arnoldiH_apply_diag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ)
    (c : Fin j) : arnoldiH A v j c c = arnoldiColCoeff A v c (Fin.last c) := by
  simp [arnoldiH_apply, Fin.last]

theorem arnoldiH_apply_subdiag (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {j : ℕ} {s c : Fin j}
    (h : (s : ℕ) = (c : ℕ) + 1) :
    arnoldiH A v j s c = (arnoldiSubdiag A v c : 𝕜) := by
  simp [arnoldiH_apply, h]

theorem arnoldiH_apply_of_gt_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {j : ℕ} {s c : Fin j}
    (h : (c : ℕ) + 1 < (s : ℕ)) : arnoldiH A v j s c = 0 := by
  have hnot : ¬ (s : ℕ) ≤ (c : ℕ) := by omega
  have hne : (s : ℕ) ≠ (c : ℕ) + 1 := by omega
  simp [arnoldiH_apply, hnot, hne]

/-- Leading $j \times j$ principal block invariance of `arnoldiH`. -/
@[simp, grind =] theorem arnoldiH_castSucc_castSucc (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (s c : Fin j) :
    arnoldiH A v (j + 1) s.castSucc c.castSucc = arnoldiH A v j s c := by
  simp [arnoldiH_apply]

/-- Bottom-left $1 \times j$ row of `arnoldiH A v (j + 1)`, equal to
$(0, \dots, 0, h_{j, j-1})$. -/
@[simp, grind =] theorem arnoldiH_last_castSucc (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (c : Fin j) :
    arnoldiH A v (j + 1) (Fin.last j) c.castSucc =
      if (c : ℕ) + 1 = j then (arnoldiSubdiag A v (j - 1) : 𝕜) else 0 := by
  have hnot : ¬ j ≤ (c : ℕ) := Nat.not_le_of_gt c.isLt
  simp only [arnoldiH_apply, Fin.val_last, Fin.val_castSucc, hnot, ↓reduceDIte]
  split_ifs with h1 h2
  · congr 2; omega
  · omega
  · omega
  · rfl

/-- Final $(j + 1) \times 1$ column of `arnoldiH A v (j + 1)`, equal to `arnoldiColCoeff A v j`. -/
@[simp, grind =] theorem arnoldiH_last_right (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I)
    (j : ℕ) (s : Fin (j + 1)) :
    arnoldiH A v (j + 1) s (Fin.last j) = arnoldiColCoeff A v j s := by
  have hs : (s : ℕ) ≤ j := Nat.lt_succ_iff.mp s.isLt
  simp [arnoldiH_apply, hs]

/-- Block-extension recurrence: `arnoldiH A v (j + 1)` extends `arnoldiH A v j` by appending the
subdiagonal row $(0, \dots, 0, h_{j, j-1})$ and the new MGS column `arnoldiColCoeff A v j`. -/
theorem arnoldiH_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    arnoldiH A v (j + 1) = Matrix.of fun s c ↦
      Fin.lastCases (arnoldiColCoeff A v j s)
        (fun c' ↦ Fin.lastCases
          (if (c' : ℕ) + 1 = j then (arnoldiSubdiag A v (j - 1) : 𝕜) else 0)
          (fun s' ↦ arnoldiH A v j s' c') s) c := by
  ext s c
  cases c using Fin.lastCases with
  | last => simp
  | cast c' =>
    cases s using Fin.lastCases with
    | last => simp
    | cast s' => simp

/-- For every $j \in \mathbb{N}$, `arnoldiH A v j` is upper Hessenberg unconditionally. -/
theorem isUpperHessenberg_arnoldiH (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    (arnoldiH A v j).IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]
  intro s c hsc
  exact arnoldiH_apply_of_gt_succ A v hsc

private lemma subdiag_smul_arnoldiVec_succ (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    (arnoldiSubdiag A v r : 𝕜) • arnoldiVec A v (r + 1) = arnoldiRes A v r := by
  rw [arnoldiVec_succ]
  rcases eq_or_ne (arnoldiRes A v r) 0 with h0 | hne
  · simp [h0, arnoldiSubdiag_def]
  · have hnorm : (arnoldiSubdiag A v r : 𝕜) ≠ 0 := by
      rw [arnoldiSubdiag_def, RCLike.ofReal_ne_zero, norm_ne_zero_iff]
      exact hne
    exact smul_inv_smul₀ hnorm _

private lemma norm_arnoldiVec_eq_zero_or_one (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    ∀ r : ℕ, ‖arnoldiVec A v r‖ = 0 ∨ ‖arnoldiVec A v r‖ = 1
  | 0 => by
    rw [arnoldiVec_zero]
    rcases eq_or_ne v 0 with rfl | hv
    · left; simp
    · right; exact norm_smul_inv_norm hv
  | r + 1 => by
    rw [arnoldiVec_succ, arnoldiSubdiag_def]
    rcases eq_or_ne (arnoldiRes A v r) 0 with h0 | hne
    · left; simp [h0]
    · right; exact norm_smul_inv_norm hne

/-- Unconditional vector-form Arnoldi step identity: for every $r \in \mathbb{N}$,
$A q_r = \sum_{s=0}^r h_{s, r} q_s + h_{r+1, r} q_{r+1}$. -/
theorem toEuclideanLin_arnoldiVec_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (r : ℕ) :
    A.toEuclideanLin (arnoldiVec A v r) =
      (∑ s : Fin (r + 1), arnoldiColCoeff A v r s • arnoldiVec A v s) +
        (arnoldiSubdiag A v r : 𝕜) • arnoldiVec A v (r + 1) := by
  rw [subdiag_smul_arnoldiVec_succ, arnoldiColCoeff_def, arnoldiRes_def,
    ← InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes]

/-- Unconditional matrix-form Arnoldi step relation: for every $j \in \mathbb{N}$,
$A Q_j = Q_j H_j + h_{j, j-1} q_j e_{j-1}^*$. -/
theorem mul_arnoldiQ_eq (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    A * arnoldiQ A v j = arnoldiQ A v j * arnoldiH A v j +
      Matrix.of fun i (c : Fin j) ↦
        if (c : ℕ) + 1 = j then (arnoldiSubdiag A v (j - 1) : 𝕜) * (arnoldiVec A v j).ofLp i
        else 0 := by
  induction j with
  | zero =>
    ext i c
    exact c.elim0
  | succ j ih =>
    ext i c
    cases c using Fin.lastCases with
    | last =>
      have hcol : (A * arnoldiQ A v (j + 1)) i (Fin.last j) =
          (A.toEuclideanLin (arnoldiVec A v j)).ofLp i := by
        simp [Matrix.mul_apply, mulVec, dotProduct, toEuclideanLin, toLpLin_apply]
      have hsum_ofLp : (∑ s : Fin (j + 1), arnoldiColCoeff A v j s • arnoldiVec A v s).ofLp i =
          ∑ s : Fin (j + 1), arnoldiColCoeff A v j s * (arnoldiVec A v s).ofLp i := by
        change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
          (∑ s : Fin (j + 1), arnoldiColCoeff A v j s • arnoldiVec A v s)) i = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hcol, toEuclideanLin_arnoldiVec_eq]
      simp only [PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.mul_apply, arnoldiQ_apply, arnoldiH_last_right, Matrix.of_apply, Fin.val_last,
        ↓reduceIte, Nat.add_sub_cancel]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    | cast c' =>
      have hleft : (A * arnoldiQ A v (j + 1)) i c'.castSucc = (A * arnoldiQ A v j) i c' := by
        simp [Matrix.mul_apply]
      have hne : (c'.castSucc : ℕ) + 1 ≠ j + 1 := by
        simp only [Fin.val_castSucc]
        exact Nat.ne_of_lt (Nat.add_lt_add_right c'.isLt 1)
      rw [hleft, ih]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, arnoldiQ_castSucc,
        arnoldiH_castSucc_castSucc, arnoldiQ_last, arnoldiH_last_castSucc, Matrix.of_apply, hne,
        ↓reduceIte, add_zero]
      congr 1
      split_ifs with hc
      · exact mul_comm _ _
      · exact (mul_zero _).symm

/-! ### 3. Non-Breakdown Equivalence, Gram–Schmidt Coincidence, and `IsArnoldiDecomp` -/

private lemma krylovSubspace_eq_span_fin {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : Module.End R M) (v : M) (j : ℕ) :
    f.krylovSubspace v j = Submodule.span R (Set.range fun r : Fin j ↦ (f ^ (r : ℕ)) v) := by
  rw [Module.End.krylovSubspace_def]
  congr 1
  ext x
  simp [Fin.exists_iff]

private lemma finrank_krylovSubspace_le (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) ≤ j := by
  rw [krylovSubspace_eq_span_fin]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin j)

/-- The $j$-th Krylov subspace has full dimension $j$ if and only if the first $j$ Krylov iterates
$v, A v, \dots, A^{j-1} v$ are $\mathbb{K}$-linearly independent. -/
theorem finrank_krylovSubspace_eq_iff_linearIndependent (A : Matrix I I 𝕜)
    (v : EuclideanSpace 𝕜 I) (j : ℕ) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j ↔
      LinearIndependent 𝕜 (fun r : Fin j ↦ (A.toEuclideanLin ^ (r : ℕ)) v) := by
  rw [krylovSubspace_eq_span_fin, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    eq_comm]
  rfl

private lemma eq_zero_of_mem_span_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {n : ℕ} {q : Fin n → E} {d : E}
    (hd : d ∈ Submodule.span 𝕜 (Set.range q)) (horth : ∀ s : Fin n, inner 𝕜 (q s) d = 0) :
    d = 0 := by
  have hall : ∀ x ∈ Submodule.span 𝕜 (Set.range q), inner 𝕜 x d = 0 := fun x hx ↦
    Submodule.span_induction (fun _ hmem ↦ by rcases hmem with ⟨s, rfl⟩; exact horth s)
      (inner_zero_left d)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hx
  exact inner_self_eq_zero.mp (hall d hd)

private lemma linearIndependent_Iic_of_fin {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j r : ℕ}
    (hli : LinearIndependent 𝕜 (fun s : Fin j ↦ (A.toEuclideanLin ^ (s : ℕ)) v)) (hr : r < j) :
    LinearIndependent 𝕜
      ((fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) ∘ ((↑) : Set.Iic r → ℕ)) :=
  hli.comp (fun x : Set.Iic r ↦ ⟨x.val, Nat.lt_of_le_of_lt x.property hr⟩)
    (fun _ _ hab ↦ Subtype.ext (Fin.mk.inj hab))

private lemma orthonormal_of_eq_gramSchmidtNormed {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I}
    {m : ℕ}
    (hli : LinearIndependent 𝕜 (fun s : Fin m ↦ (A.toEuclideanLin ^ (s : ℕ)) v))
    (heq : ∀ s < m,
      arnoldiVec A v s =
        InnerProductSpace.gramSchmidtNormed 𝕜 (fun k : ℕ ↦ (A.toEuclideanLin ^ k) v) s) :
    Orthonormal 𝕜 (fun s : Fin m ↦ arnoldiVec A v s) := by
  set u : ℕ → EuclideanSpace 𝕜 I := fun k ↦ (A.toEuclideanLin ^ k) v
  refine ⟨fun s ↦ ?_, fun {s t} hst ↦ ?_⟩
  · dsimp only
    rw [heq s s.isLt]
    exact InnerProductSpace.gramSchmidtNormed_unit_length_coe (𝕜 := 𝕜) (f := u) (s : ℕ)
      (linearIndependent_Iic_of_fin hli s.isLt)
  · dsimp only
    rw [heq s s.isLt, heq t t.isLt, InnerProductSpace.gramSchmidtNormed,
      InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal 𝕜 u (Fin.val_ne_of_ne hst), mul_zero, mul_zero]

private lemma span_arnoldiVec_of_eq_gramSchmidtNormed {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I}
    {m : ℕ}
    (heq : ∀ s < m,
      arnoldiVec A v s =
        InnerProductSpace.gramSchmidtNormed 𝕜 (fun k : ℕ ↦ (A.toEuclideanLin ^ k) v) s) :
    Submodule.span 𝕜 (Set.range fun s : Fin m ↦ arnoldiVec A v s) =
      Module.End.krylovSubspace A.toEuclideanLin v m := by
  set u : ℕ → EuclideanSpace 𝕜 I := fun k ↦ (A.toEuclideanLin ^ k) v
  have hrange : (Set.range fun s : Fin m ↦ arnoldiVec A v s) =
      InnerProductSpace.gramSchmidtNormed 𝕜 u '' Set.Iio m := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨s, s.isLt, (heq s s.isLt).symm.trans hs⟩,
      fun ⟨s, hs, hx⟩ ↦ ⟨⟨s, hs⟩, (heq s hs).trans hx⟩⟩
  rw [hrange, InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iio,
    Module.End.krylovSubspace_def]

private lemma arnoldiRes_eq_inv_norm_smul_gramSchmidt {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I}
    {r : ℕ}
    (hli : LinearIndependent 𝕜 (fun s : Fin (r + 1) ↦ (A.toEuclideanLin ^ (s : ℕ)) v))
    (heq : ∀ s < r + 1,
      arnoldiVec A v s =
        InnerProductSpace.gramSchmidtNormed 𝕜 (fun k : ℕ ↦ (A.toEuclideanLin ^ k) v) s) :
    arnoldiRes A v r =
      (‖InnerProductSpace.gramSchmidt 𝕜 (fun k : ℕ ↦ (A.toEuclideanLin ^ k) v) r‖ : 𝕜)⁻¹ •
        InnerProductSpace.gramSchmidt 𝕜 (fun k : ℕ ↦ (A.toEuclideanLin ^ k) v) (r + 1) := by
  let f : Module.End 𝕜 (EuclideanSpace 𝕜 I) := A.toEuclideanLin
  set u : ℕ → EuclideanSpace 𝕜 I := fun k ↦ (f ^ k) v
  set q : Fin (r + 1) → EuclideanSpace 𝕜 I := fun s ↦ arnoldiVec A v s
  set γ : 𝕜 := (‖InnerProductSpace.gramSchmidt 𝕜 u r‖ : 𝕜)⁻¹
  have hq_orth : Orthonormal 𝕜 q := orthonormal_of_eq_gramSchmidtNormed hli heq
  have hspan : Submodule.span 𝕜 (Set.range q) = f.krylovSubspace v (r + 1) :=
    span_arnoldiVec_of_eq_gramSchmidtNormed heq
  have hmem1 : arnoldiRes A v r - f (q (Fin.last r)) ∈ f.krylovSubspace v (r + 1) := by
    change arnoldiRes A v r - A.toEuclideanLin (arnoldiVec A v r) ∈ f.krylovSubspace v (r + 1)
    rw [← hspan, arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, sub_sub_cancel_left]
    exact neg_mem (Submodule.sum_mem _ fun s _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
  have hgs_diff : InnerProductSpace.gramSchmidt 𝕜 u r - u r ∈ f.krylovSubspace v r := by
    rw [InnerProductSpace.gramSchmidt_def 𝕜 u r, sub_sub_cancel_left]
    refine neg_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
    rw [Submodule.starProjection_singleton]
    refine Submodule.smul_mem _ _ ?_
    rw [Module.End.krylovSubspace_def, ← InnerProductSpace.span_gramSchmidt_Iio 𝕜 u r]
    exact Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩
  have hmap_le : (f.krylovSubspace v r).map f ≤ f.krylovSubspace v (r + 1) := by
    rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hfk : f ((f ^ k) v) = (f ^ (k + 1)) v := by rw [pow_succ']; rfl
    rw [hfk]
    exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hk)
  have hmem2 : f (q (Fin.last r)) - γ • u (r + 1) ∈ f.krylovSubspace v (r + 1) := by
    have hlast : q (Fin.last r) = γ • InnerProductSpace.gramSchmidt 𝕜 u r :=
      heq r (Nat.lt_succ_self r)
    have hfu : f (u r) = u (r + 1) := by
      change f ((f ^ r) v) = (f ^ (r + 1)) v
      rw [pow_succ']
      rfl
    rw [hlast, map_smul, ← hfu, ← smul_sub, ← map_sub]
    exact Submodule.smul_mem _ _ (hmap_le (Submodule.mem_map_of_mem hgs_diff))
  have hmem3 : γ • u (r + 1) - γ • InnerProductSpace.gramSchmidt 𝕜 u (r + 1) ∈
      f.krylovSubspace v (r + 1) := by
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have hgs_succ : u (r + 1) - InnerProductSpace.gramSchmidt 𝕜 u (r + 1) =
        ∑ k ∈ Finset.Iio (r + 1),
          (𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 u k).starProjection (u (r + 1)) := by
      rw [InnerProductSpace.gramSchmidt_def 𝕜 u (r + 1), sub_sub_cancel]
    rw [hgs_succ]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    rw [Submodule.starProjection_singleton]
    refine Submodule.smul_mem _ _ ?_
    rw [Module.End.krylovSubspace_def, ← InnerProductSpace.span_gramSchmidt_Iio 𝕜 u (r + 1)]
    exact Submodule.subset_span ⟨k, Finset.mem_Iio.mp hk, rfl⟩
  have hd_mem : arnoldiRes A v r - γ • InnerProductSpace.gramSchmidt 𝕜 u (r + 1) ∈
      Submodule.span 𝕜 (Set.range q) := by
    rw [hspan]
    have hadd := add_mem (add_mem hmem1 hmem2) hmem3
    convert hadd using 1
    abel
  have hd_orth : ∀ s : Fin (r + 1),
      inner 𝕜 (q s) (arnoldiRes A v r - γ • InnerProductSpace.gramSchmidt 𝕜 u (r + 1)) = 0 := by
    intro s
    rw [inner_sub_right, arnoldiRes_def, InnerProductSpace.inner_mgsFinalRes_eq_zero hq_orth,
      inner_smul_right]
    have hqs : q s = InnerProductSpace.gramSchmidtNormed 𝕜 u s := heq s s.isLt
    rw [hqs, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_orthogonal 𝕜 u s.isLt.ne, mul_zero, mul_zero, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_mem_span_of_inner_eq_zero hd_mem hd_orth)

private lemma arnoldiVec_eq_gramSchmidtNormed_of_linearIndependent {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hli : LinearIndependent 𝕜 (fun r : Fin j ↦ (A.toEuclideanLin ^ (r : ℕ)) v)) :
    ∀ r < j, arnoldiVec A v r =
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) r := by
  set u : ℕ → EuclideanSpace 𝕜 I := fun m ↦ (A.toEuclideanLin ^ m) v
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases r with _ | r
    · have h0 : (0 : ℕ) = ⊥ := rfl
      rw [arnoldiVec_zero, InnerProductSpace.gramSchmidtNormed, h0,
        InnerProductSpace.gramSchmidt_bot]
      rfl
    · have hli_r : LinearIndependent 𝕜
          (fun s : Fin (r + 1) ↦ (A.toEuclideanLin ^ (s : ℕ)) v) :=
        hli.comp (Fin.castLE hr.le) (Fin.castLE_injective hr.le)
      have heq_r : ∀ s < r + 1, arnoldiVec A v s = InnerProductSpace.gramSchmidtNormed 𝕜 u s :=
        fun s hs ↦ ih s hs (hs.trans hr)
      have hres := arnoldiRes_eq_inv_norm_smul_gramSchmidt hli_r heq_r
      have hgr_ne : InnerProductSpace.gramSchmidt 𝕜 u r ≠ 0 :=
        InnerProductSpace.gramSchmidt_ne_zero_coe r
          (linearIndependent_Iic_of_fin hli (Nat.lt_of_succ_lt hr))
      let nr : ℝ := ‖InnerProductSpace.gramSchmidt 𝕜 u r‖
      let ns : ℝ := ‖InnerProductSpace.gramSchmidt 𝕜 u (r + 1)‖
      have hnr_pos : 0 < nr := norm_pos_iff.mpr hgr_ne
      have hnr_K : (nr : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnr_pos.ne'
      have hsub : arnoldiSubdiag A v r = nr⁻¹ * ns := by
        rw [arnoldiSubdiag_def, hres, norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_pos hnr_pos]
      rw [arnoldiVec_succ, hsub, hres, InnerProductSpace.gramSchmidtNormed, smul_smul]
      congr 1
      change (((nr⁻¹ * ns : ℝ) : 𝕜)⁻¹ * (nr : 𝕜)⁻¹) = (ns : 𝕜)⁻¹
      push_cast
      field_simp [hnr_K]

/-- Under non-breakdown $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, every Arnoldi vector $q_r$
($r < j$) coincides with the normalized Gram–Schmidt vector of $(A^m v)_{m \in \mathbb{N}}$. -/
theorem arnoldiVec_eq_gramSchmidtNormed {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) {r : ℕ}
    (hr : r < j) :
    arnoldiVec A v r =
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) r :=
  arnoldiVec_eq_gramSchmidtNormed_of_linearIndependent
    ((finrank_krylovSubspace_eq_iff_linearIndependent A v j).mp hdim) r hr

/-- Under $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, every prior subdiagonal norm $h_{r+1, r}$
($r + 1 < j$) is strictly positive. -/
theorem arnoldiSubdiag_pos_of_lt {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) {r : ℕ}
    (hr : r + 1 < j) : 0 < arnoldiSubdiag A v r := by
  have hli := (finrank_krylovSubspace_eq_iff_linearIndependent A v j).mp hdim
  have hli_r : LinearIndependent 𝕜 (fun s : Fin (r + 1) ↦ (A.toEuclideanLin ^ (s : ℕ)) v) :=
    hli.comp (Fin.castLE hr.le) (Fin.castLE_injective hr.le)
  have heq_r : ∀ s < r + 1, arnoldiVec A v s =
      InnerProductSpace.gramSchmidtNormed 𝕜 (fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) s :=
    fun s hs ↦ arnoldiVec_eq_gramSchmidtNormed hdim (hs.trans hr)
  have hgr_pos : 0 < ‖InnerProductSpace.gramSchmidt 𝕜
      (fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) r‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero_coe r
      (linearIndependent_Iic_of_fin hli (Nat.lt_of_succ_lt hr)))
  have hgs_pos : 0 < ‖InnerProductSpace.gramSchmidt 𝕜
      (fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) (r + 1)‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero_coe (r + 1)
      (linearIndependent_Iic_of_fin hli hr))
  rw [arnoldiSubdiag_def, arnoldiRes_eq_inv_norm_smul_gramSchmidt hli_r heq_r, norm_smul,
    norm_inv, RCLike.norm_ofReal, abs_of_pos hgr_pos]
  exact mul_pos (inv_pos.mpr hgr_pos) hgs_pos

/-- Under $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, the first $j$ Arnoldi vectors are
orthonormal in $\ell^2(I, \mathbb{K})$. -/
theorem orthonormal_arnoldiVec {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Orthonormal 𝕜 (fun r : Fin j ↦ arnoldiVec A v r) :=
  orthonormal_of_eq_gramSchmidtNormed
    ((finrank_krylovSubspace_eq_iff_linearIndependent A v j).mp hdim)
    fun _ hs ↦ arnoldiVec_eq_gramSchmidtNormed hdim hs

/-- Under $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, the Arnoldi basis matrix satisfies
$Q_j^* Q_j = I_j$. -/
theorem conjTranspose_arnoldiQ_mul_self {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    (arnoldiQ A v j)ᴴ * arnoldiQ A v j = 1 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_arnoldiVec hdim)
  ext r s
  have hcol := inner_matrix_col_col (𝕜 := 𝕜) (arnoldiQ A v j) (arnoldiQ A v j) r s
  have htr : WithLp.toLp 2 ((arnoldiQ A v j)ᵀ r) = arnoldiVec A v r := by
    ext i; rfl
  have hts : WithLp.toLp 2 ((arnoldiQ A v j)ᵀ s) = arnoldiVec A v s := by
    ext i; rfl
  rw [htr, hts, horth r s] at hcol
  simpa [Matrix.one_apply] using hcol.symm

/-- Under $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, the first $j$ Arnoldi vectors span
$\mathcal{K}_j(A, v)$ inside `EuclideanSpace 𝕜 I`. -/
theorem span_arnoldiVec_eq_krylovSubspace {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Submodule.span 𝕜 (Set.range fun r : Fin j ↦ arnoldiVec A v r) =
      Module.End.krylovSubspace A.toEuclideanLin v j :=
  span_arnoldiVec_of_eq_gramSchmidtNormed fun _ hs ↦ arnoldiVec_eq_gramSchmidtNormed hdim hs

/-- Under $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, the columns of `arnoldiQ A v j` span
$\mathcal{K}_j(A_{\mathrm{mulVec}}, v)$ inside $I \to \mathbb{K}$. -/
theorem span_col_arnoldiQ_eq_krylovSubspace {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Submodule.span 𝕜 (Set.range fun r : Fin j ↦ fun i : I ↦ arnoldiQ A v j i r) =
      Module.End.krylovSubspace A.mulVecLin v.ofLp j := by
  let e : EuclideanSpace 𝕜 I ≃ₗ[𝕜] (I → 𝕜) := WithLp.linearEquiv 2 𝕜 (I → 𝕜)
  have hpow : ∀ m : ℕ, e ((A.toEuclideanLin ^ m) v) = (A.mulVecLin ^ m) v.ofLp := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hl : (A.toEuclideanLin ^ (m + 1)) v = A.toEuclideanLin ((A.toEuclideanLin ^ m) v) := by
        rw [pow_succ']; rfl
      have hr : (A.mulVecLin ^ (m + 1)) v.ofLp = A.mulVecLin ((A.mulVecLin ^ m) v.ofLp) := by
        rw [pow_succ']; rfl
      rw [hl, hr]
      change A.mulVecLin (e ((A.toEuclideanLin ^ m) v)) =
        A.mulVecLin ((A.mulVecLin ^ m) v.ofLp)
      rw [ih]
  have hmap := congr_arg (Submodule.map e.toLinearMap) (span_arnoldiVec_eq_krylovSubspace hdim)
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  rw [Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp] at hmap
  have hlhs : (e.toLinearMap ∘ fun r : Fin j ↦ arnoldiVec A v r) =
      fun r : Fin j ↦ fun i : I ↦ arnoldiQ A v j i r := rfl
  have hrhs : (e.toLinearMap ∘ fun m : ℕ ↦ (A.toEuclideanLin ^ m) v) =
      fun m : ℕ ↦ (A.mulVecLin ^ m) v.ofLp := funext hpow
  rw [hlhs, hrhs, ← Module.End.krylovSubspace_def] at hmap
  exact hmap

/-- Converse non-breakdown lemma: if $v \ne 0$ and $h_{r+1, r} \ne 0$ for all $r + 1 < j$
($j \ge 1$), then $(v, A v, \dots, A^{j-1} v)$ is linearly independent. -/
private lemma linearIndependent_of_arnoldiSubdiag_ne_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j) (hv : v ≠ 0)
    (hsub : ∀ r : ℕ, r + 1 < j → arnoldiSubdiag A v r ≠ 0) :
    LinearIndependent 𝕜 (fun r : Fin j ↦ (A.toEuclideanLin ^ (r : ℕ)) v) := by
  set f := A.toEuclideanLin
  set u : ℕ → EuclideanSpace 𝕜 I := fun m ↦ (f ^ m) v
  suffices ∀ k : ℕ, 1 ≤ k → k ≤ j → LinearIndependent 𝕜 (fun r : Fin k ↦ u r) from
    this j hj le_rfl
  intro k hk1 hkj
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 : g 0 • v = 0 := by simpa [u] using hg
    exact (smul_eq_zero.mp h0).resolve_right hv
  | succ k hk1 ih =>
    have hli_k : LinearIndependent 𝕜 (fun r : Fin k ↦ u r) := ih (Nat.le_of_succ_le hkj)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
    have hsub_m : arnoldiSubdiag A v m ≠ 0 := hsub m hkj
    have heq_m : ∀ s < m + 1, arnoldiVec A v s = InnerProductSpace.gramSchmidtNormed 𝕜 u s :=
      arnoldiVec_eq_gramSchmidtNormed_of_linearIndependent hli_k
    have hres_m := arnoldiRes_eq_inv_norm_smul_gramSchmidt hli_k heq_m
    have hgs_ne : InnerProductSpace.gramSchmidt 𝕜 u (m + 1) ≠ 0 := by
      intro hzero
      apply hsub_m
      rw [arnoldiSubdiag_eq_zero_iff, hres_m, hzero, smul_zero]
    have hu_not_mem : u (m + 1) ∉ Submodule.span 𝕜 (Set.range fun r : Fin (m + 1) ↦ u r) := by
      intro hmem
      have hspan_eq : Submodule.span 𝕜 (Set.range fun r : Fin (m + 1) ↦ u r) =
          Submodule.span 𝕜 (InnerProductSpace.gramSchmidt 𝕜 u '' Set.Iio (m + 1)) := by
        rw [InnerProductSpace.span_gramSchmidt_Iio, ← Module.End.krylovSubspace_def,
          krylovSubspace_eq_span_fin]
      rw [hspan_eq] at hmem
      have hgs_mem : InnerProductSpace.gramSchmidt 𝕜 u (m + 1) ∈
          Submodule.span 𝕜 (InnerProductSpace.gramSchmidt 𝕜 u '' Set.Iio (m + 1)) := by
        rw [InnerProductSpace.gramSchmidt_def 𝕜 u (m + 1)]
        refine Submodule.sub_mem _ hmem (Submodule.sum_mem _ fun s hs ↦ ?_)
        rw [Submodule.starProjection_singleton]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, Finset.mem_Iio.mp hs, rfl⟩)
      have horth_all : ∀ x ∈ Submodule.span 𝕜
          (InnerProductSpace.gramSchmidt 𝕜 u '' Set.Iio (m + 1)),
          inner 𝕜 x (InnerProductSpace.gramSchmidt 𝕜 u (m + 1)) = 0 := fun x hx ↦
        Submodule.span_induction
          (fun _ hmem' ↦ by
            rcases hmem' with ⟨s, hs, rfl⟩
            exact InnerProductSpace.gramSchmidt_orthogonal 𝕜 u hs.ne)
          (inner_zero_left _)
          (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hx
      exact hgs_ne (inner_self_eq_zero.mp (horth_all _ hgs_mem))
    rw [Fintype.linearIndependent_iff] at hli_k ⊢
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hg_last : g (Fin.last (m + 1)) = 0 := by
      by_contra hne
      apply hu_not_mem
      have hcomb : u (m + 1) = ∑ r : Fin (m + 1),
          (-(g (Fin.last (m + 1)))⁻¹ * g r.castSucc) • u r := by
        apply smul_right_injective _ hne
        dsimp only
        rw [Finset.smul_sum]
        have hsum : ∑ x : Fin (m + 1),
            g (Fin.last (m + 1)) • ((-(g (Fin.last (m + 1)))⁻¹ * g x.castSucc) • u x) =
            - ∑ x : Fin (m + 1), g x.castSucc • u x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [smul_smul, ← neg_smul]
          congr 1
          field_simp [hne]
        rw [hsum]
        exact eq_neg_of_add_eq_zero_right hg
      rw [hcomb]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [hg_last, zero_smul, add_zero] at hg
    intro i
    cases i using Fin.lastCases with
    | last => exact hg_last
    | cast r => exact hli_k (fun s ↦ g s.castSucc) hg r

/-- For $j \ge 1$, Krylov linear independence is equivalent to $v \ne 0$ and nonvanishing of all
prior Arnoldi subdiagonal norms $h_{r+1, r}$ ($r + 1 < j$). -/
theorem linearIndependent_krylov_iff_arnoldiSubdiag_ne_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j) :
    LinearIndependent 𝕜 (fun r : Fin j ↦ (A.toEuclideanLin ^ (r : ℕ)) v) ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → arnoldiSubdiag A v r ≠ 0 := by
  refine ⟨fun hli ↦ ⟨?_, fun r hr ↦ ?_⟩,
    fun ⟨hv, hsub⟩ ↦ linearIndependent_of_arnoldiSubdiag_ne_zero hj hv hsub⟩
  · have h0 := hli.ne_zero (⟨0, hj⟩ : Fin j)
    simpa using h0
  · exact (arnoldiSubdiag_pos_of_lt
      ((finrank_krylovSubspace_eq_iff_linearIndependent A v j).mpr hli) hr).ne'

/-- For $j \ge 1$, $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$ holds if and only if $v \ne 0$ and
$h_{r+1, r} \ne 0$ for every $r + 1 < j$. -/
theorem finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → arnoldiSubdiag A v r ≠ 0 :=
  (finrank_krylovSubspace_eq_iff_linearIndependent A v j).trans
    (linearIndependent_krylov_iff_arnoldiSubdiag_ne_zero hj)

/-- For $j \ge 1$, $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$ holds if and only if $v \ne 0$ and
$0 < h_{r+1, r}$ for every $r + 1 < j$. -/
theorem finrank_krylovSubspace_eq_iff_arnoldiSubdiag_pos {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j ↔
      v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → 0 < arnoldiSubdiag A v r := by
  rw [finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hj]
  refine and_congr_right' (forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_)
  exact ⟨fun hne ↦ lt_of_le_of_ne (arnoldiSubdiag_nonneg A v r) hne.symm, ne_of_gt⟩

/-- Four-way non-breakdown equivalence for $j \ge 1$ steps of Modified Gram–Schmidt Arnoldi
orthogonalization. -/
theorem arnoldi_nonbreakdown_tfae (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) {j : ℕ}
    (hj : 1 ≤ j) :
    List.TFAE
      [Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j,
       LinearIndependent 𝕜 (fun r : Fin j ↦ (A.toEuclideanLin ^ (r : ℕ)) v),
       v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → arnoldiSubdiag A v r ≠ 0,
       v ≠ 0 ∧ ∀ r : ℕ, r + 1 < j → 0 < arnoldiSubdiag A v r] := by
  tfae_have 1 ↔ 2 := finrank_krylovSubspace_eq_iff_linearIndependent A v j
  tfae_have 1 ↔ 3 := finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hj
  tfae_have 1 ↔ 4 := finrank_krylovSubspace_eq_iff_arnoldiSubdiag_pos hj
  tfae_finish

/-- Constructive realization of `Matrix.IsArnoldiDecomp`: for $j \ge 1$ with
$\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$, the MGS Arnoldi matrices $(Q_j, H_j, h_{j, j-1}, q_j)$
form an exact $j$-step Arnoldi decomposition of $A$. -/
theorem isArnoldiDecomp_arnoldi {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hj : 1 ≤ j) (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    A.IsArnoldiDecomp (arnoldiQ A v j) (arnoldiH A v j)
      (arnoldiSubdiag A v (j - 1) : 𝕜) (arnoldiVec A v j) := by
  rw [isArnoldiDecomp_iff]
  refine ⟨conjTranspose_arnoldiQ_mul_self hdim, ?_, norm_arnoldiVec_eq_zero_or_one A v j,
    isUpperHessenberg_arnoldiH A v j, mul_arnoldiQ_eq A v j⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have horth_res : ∀ r : Fin (m + 1),
      inner 𝕜 (arnoldiVec A v r) (arnoldiVec A v (m + 1)) = 0 := by
    intro r
    rw [arnoldiVec_succ, inner_smul_right, arnoldiRes_def,
      InnerProductSpace.inner_mgsFinalRes_eq_zero (orthonormal_arnoldiVec hdim) _ r, mul_zero]
  apply WithLp.ofLp_injective 2
  ext r
  simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
    conjTranspose_apply, arnoldiQ_apply, WithLp.ofLp_zero, Pi.zero_apply]
  have hr := horth_res r
  rw [PiLp.inner_apply] at hr
  simpa [RCLike.inner_apply, mul_comm] using hr

/-- Galerkin compression identity for constructive MGS Arnoldi: $Q_j^* A Q_j = H_j$. -/
theorem conjTranspose_arnoldiQ_mul_mul {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hj : 1 ≤ j) (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    (arnoldiQ A v j)ᴴ * A * arnoldiQ A v j = arnoldiH A v j :=
  (isArnoldiDecomp_arnoldi hj hdim).conjTranspose_mul_mul

/-! ### 4. Continuation vs Invariant-Subspace Breakdown Dichotomy -/

/-- When $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$ and $\mathcal{K}_j(A, v) <
\mathcal{K}_{j+1}(A, v)$, the $(j + 1)$-th Krylov subspace has full dimension $j + 1$. -/
theorem finrank_krylovSubspace_succ_of_lt {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j)
    (hlt : Module.End.krylovSubspace A.toEuclideanLin v j <
      Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) :
    Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) = j + 1 := by
  have hgt : j < Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) :=
    hdim.symm.trans_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  exact le_antisymm (finrank_krylovSubspace_le A v (j + 1)) hgt

/-- Continuation branch ($h_{j, j-1} > 0$): if $j \ge 1$, $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) =
j$, and $\mathcal{K}_j(A, v) < \mathcal{K}_{j+1}(A, v)$, then `0 < arnoldiSubdiag A v (j - 1)`. -/
theorem arnoldiSubdiag_pos_of_krylovSubspace_lt {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I}
    {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j)
    (hlt : Module.End.krylovSubspace A.toEuclideanLin v j <
      Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) :
    0 < arnoldiSubdiag A v (j - 1) :=
  arnoldiSubdiag_pos_of_lt (finrank_krylovSubspace_succ_of_lt hdim hlt) (by omega)

/-- Continuation branch ($\|q_j\| = 1$): if $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$ and
$\mathcal{K}_j(A, v) < \mathcal{K}_{j+1}(A, v)$, then `‖arnoldiVec A v j‖ = 1`. -/
theorem norm_arnoldiVec_eq_one_of_krylovSubspace_lt {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I}
    {j : ℕ} (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j)
    (hlt : Module.End.krylovSubspace A.toEuclideanLin v j <
      Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) :
    ‖arnoldiVec A v j‖ = 1 :=
  (orthonormal_arnoldiVec (finrank_krylovSubspace_succ_of_lt hdim hlt)).1 (Fin.last j)

/-- Continuation branch (extended orthonormality): if $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$
and $\mathcal{K}_j(A, v) < \mathcal{K}_{j+1}(A, v)$, then $(q_0, \dots, q_j)$ is orthonormal. -/
theorem orthonormal_arnoldiVec_succ_of_krylovSubspace_lt {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ}
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j)
    (hlt : Module.End.krylovSubspace A.toEuclideanLin v j <
      Module.End.krylovSubspace A.toEuclideanLin v (j + 1)) :
    Orthonormal 𝕜 (fun r : Fin (j + 1) ↦ arnoldiVec A v r) :=
  orthonormal_arnoldiVec (finrank_krylovSubspace_succ_of_lt hdim hlt)

/-- Five-way equivalence characterizing exact invariant-subspace breakdown at step $j \ge 1$ under
$\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$. -/
theorem arnoldi_breakdown_tfae {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    List.TFAE
      [Module.End.krylovSubspace A.toEuclideanLin v (j + 1) =
         Module.End.krylovSubspace A.toEuclideanLin v j,
       (Module.End.krylovSubspace A.toEuclideanLin v j).map A.toEuclideanLin ≤
         Module.End.krylovSubspace A.toEuclideanLin v j,
       arnoldiSubdiag A v (j - 1) = 0,
       arnoldiRes A v (j - 1) = 0,
       A * arnoldiQ A v j = arnoldiQ A v j * arnoldiH A v j] := by
  tfae_have 1 ↔ 2 := Module.End.krylovSubspace_succ_eq_self_iff hj
  tfae_have 3 ↔ 4 := arnoldiSubdiag_eq_zero_iff
  tfae_have 2 → 4 := by
    intro hinv
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    change arnoldiRes A v m = 0
    have hspan := span_arnoldiVec_eq_krylovSubspace hdim
    have hqm : arnoldiVec A v m ∈ Module.End.krylovSubspace A.toEuclideanLin v (m + 1) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨Fin.last m, rfl⟩
    have hAqm : A.toEuclideanLin (arnoldiVec A v m) ∈
        Submodule.span 𝕜 (Set.range fun r : Fin (m + 1) ↦ arnoldiVec A v r) := by
      rw [hspan]
      exact hinv (Submodule.mem_map_of_mem hqm)
    have hres_mem : arnoldiRes A v m ∈
        Submodule.span 𝕜 (Set.range fun r : Fin (m + 1) ↦ arnoldiVec A v r) := by
      rw [arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum]
      exact Submodule.sub_mem _ hAqm
        (Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
    exact eq_zero_of_mem_span_of_inner_eq_zero hres_mem fun r ↦ by
      rw [arnoldiRes_def]
      exact InnerProductSpace.inner_mgsFinalRes_eq_zero (orthonormal_arnoldiVec hdim) _ r
  tfae_have 3 → 5 := fun hsub ↦
    (isArnoldiDecomp_arnoldi hj hdim).mul_eq_of_eq_zero (by simp [hsub])
  tfae_have 5 → 2 := by
    intro hAQ
    rw [← span_arnoldiVec_eq_krylovSubspace hdim, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    have hcol : A.toEuclideanLin (arnoldiVec A v c) =
        ∑ s : Fin j, arnoldiH A v j s c • arnoldiVec A v s := by
      apply WithLp.ofLp_injective 2
      ext i
      have hi := congr_fun (congr_fun hAQ i) c
      simp only [Matrix.mul_apply, arnoldiQ_apply] at hi
      have hsum_ofLp : (∑ s : Fin j, arnoldiH A v j s c • arnoldiVec A v s).ofLp i =
          ∑ s : Fin j, arnoldiH A v j s c * (arnoldiVec A v s).ofLp i := by
        change (WithLp.linearEquiv 2 𝕜 (I → 𝕜)
          (∑ s : Fin j, arnoldiH A v j s c • arnoldiVec A v s)) i = _
        rw [map_sum, Finset.sum_apply]
        rfl
      rw [hsum_ofLp]
      simpa [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm] using hi
    rw [hcol]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  tfae_finish

/-- Invariant breakdown equivalence: $\mathcal{K}_{j+1}(A, v) = \mathcal{K}_j(A, v)$ iff
$h_{j, j-1} = 0$. -/
theorem krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Module.End.krylovSubspace A.toEuclideanLin v (j + 1) =
        Module.End.krylovSubspace A.toEuclideanLin v j ↔
      arnoldiSubdiag A v (j - 1) = 0 :=
  (arnoldi_breakdown_tfae hj hdim).out 1 3

/-- Invariant breakdown equivalence: $A(\mathcal{K}_j(A, v)) \le \mathcal{K}_j(A, v)$ iff
$h_{j, j-1} = 0$. -/
theorem map_krylovSubspace_le_iff_arnoldiSubdiag_eq_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    (Module.End.krylovSubspace A.toEuclideanLin v j).map A.toEuclideanLin ≤
        Module.End.krylovSubspace A.toEuclideanLin v j ↔
      arnoldiSubdiag A v (j - 1) = 0 :=
  (arnoldi_breakdown_tfae hj hdim).out 2 3

/-- Invariant breakdown equivalence: $\mathcal{K}_{j+1}(A, v) = \mathcal{K}_j(A, v)$ iff
`arnoldiRes A v (j - 1) = 0`. -/
theorem krylovSubspace_succ_eq_self_iff_arnoldiRes_eq_zero {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Module.End.krylovSubspace A.toEuclideanLin v (j + 1) =
        Module.End.krylovSubspace A.toEuclideanLin v j ↔
      arnoldiRes A v (j - 1) = 0 :=
  (arnoldi_breakdown_tfae hj hdim).out 1 4

/-- Invariant breakdown equivalence: $\mathcal{K}_{j+1}(A, v) = \mathcal{K}_j(A, v)$ iff
$A Q_j = Q_j H_j$. -/
theorem krylovSubspace_succ_eq_self_iff_mul_arnoldiQ_eq {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    Module.End.krylovSubspace A.toEuclideanLin v (j + 1) =
        Module.End.krylovSubspace A.toEuclideanLin v j ↔
      A * arnoldiQ A v j = arnoldiQ A v j * arnoldiH A v j :=
  (arnoldi_breakdown_tfae hj hdim).out 1 5

/-- Invariant breakdown equivalence: $h_{j, j-1} = 0$ iff $A Q_j = Q_j H_j$. -/
theorem arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq {A : Matrix I I 𝕜}
    {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    arnoldiSubdiag A v (j - 1) = 0 ↔ A * arnoldiQ A v j = arnoldiQ A v j * arnoldiH A v j :=
  (arnoldi_breakdown_tfae hj hdim).out 3 5

/-- Sharp step-$j$ Arnoldi dichotomy: either $h_{j, j-1} > 0$ and the Krylov subspace strictly
expands to orthonormal dimension $j + 1$, or $h_{j, j-1} = 0$ and $A Q_j = Q_j H_j$ on the
$A$-invariant subspace $\mathcal{K}_j(A, v)$. -/
theorem arnoldi_step_dichotomy {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j) :
    (0 < arnoldiSubdiag A v (j - 1) ∧
      Module.End.krylovSubspace A.toEuclideanLin v j <
        Module.End.krylovSubspace A.toEuclideanLin v (j + 1) ∧
      Orthonormal 𝕜 (fun r : Fin (j + 1) ↦ arnoldiVec A v r)) ∨
    (arnoldiSubdiag A v (j - 1) = 0 ∧
      Module.End.krylovSubspace A.toEuclideanLin v (j + 1) =
        Module.End.krylovSubspace A.toEuclideanLin v j ∧
      A * arnoldiQ A v j = arnoldiQ A v j * arnoldiH A v j) := by
  rcases eq_or_ne (Module.End.krylovSubspace A.toEuclideanLin v (j + 1))
      (Module.End.krylovSubspace A.toEuclideanLin v j) with heq | hne
  · right
    have hsub := (krylovSubspace_succ_eq_self_iff_arnoldiSubdiag_eq_zero hj hdim).mp heq
    exact ⟨hsub, heq, (arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq hj hdim).mp hsub⟩
  · left
    have hlt : Module.End.krylovSubspace A.toEuclideanLin v j <
        Module.End.krylovSubspace A.toEuclideanLin v (j + 1) :=
      lt_of_le_of_ne (Module.End.krylovSubspace_mono A.toEuclideanLin v (Nat.le_succ j)) hne.symm
    exact ⟨arnoldiSubdiag_pos_of_krylovSubspace_lt hj hdim hlt, hlt,
      orthonormal_arnoldiVec_succ_of_krylovSubspace_lt hdim hlt⟩

end ArnoldiMGS

/-! ### 5. Unreduced Upper-Hessenberg Eigenvector Nonvanishing -/

section UnreducedHessenberg

/-- Over any field $K$, every nonzero eigenvector $u$ ($H u = \mu u$, $u \ne 0$) of an unreduced
$j \times j$ upper-Hessenberg matrix $H$ ($j \ge 1$) has a nonzero final coordinate
$u_{j-1} \ne 0$. -/
theorem IsUpperHessenberg.eigenvector_last_ne_zero {K : Type*} [Field K] {j : ℕ} (hj : 1 ≤ j)
    {H : Matrix (Fin j) (Fin j) K} (hH : H.IsUpperHessenberg)
    (hunred : ∀ r : ℕ, ∀ hr : r + 1 < j, H ⟨r + 1, hr⟩ ⟨r, Nat.lt_of_succ_lt hr⟩ ≠ 0)
    {u : Fin j → K} {μ : K} (heig : H *ᵥ u = μ • u) (hu : u ≠ 0) :
    u ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ 0 := by
  intro hlast
  suffices ∀ d : ℕ, ∀ k : Fin j, j - 1 - d ≤ (k : ℕ) → u k = 0 by
    apply hu
    ext k
    exact this (j - 1) k (by omega)
  intro d
  induction d with
  | zero =>
    intro k hk
    have hkj : k = ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
      ext
      simp only
      omega
    exact hkj ▸ hlast
  | succ d ih =>
    intro k hk
    by_cases hprev : j - 1 - d ≤ (k : ℕ)
    · exact ih k hprev
    · have hr : (k : ℕ) + 1 < j := by omega
      let r' : Fin j := ⟨(k : ℕ) + 1, hr⟩
      have hur' : u r' = 0 := ih r' (by simp [r']; omega)
      have hrow := congr_fun heig r'
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hur', mul_zero] at hrow
      rw [Finset.sum_eq_single k] at hrow
      · have hsub_ne : H r' k ≠ 0 := by
          have hk_eq : k = ⟨(k : ℕ), Nat.lt_of_succ_lt hr⟩ := rfl
          exact hk_eq ▸ hunred (k : ℕ) hr
        exact (mul_eq_zero.mp hrow).resolve_left hsub_ne
      · intro s _ hsk
        rcases lt_trichotomy (s : ℕ) (k : ℕ) with hlt | heq | hgt
        · have hH0 : H r' s = 0 := isUpperHessenberg_fin_iff.mp hH r' s (by simp [r']; omega)
          rw [hH0, zero_mul]
        · exact absurd (Fin.ext heq) hsk
        · rw [ih s (by omega), mul_zero]
      · intro hk_mem
        exact absurd (Finset.mem_univ k) hk_mem

/-- Specialization to constructive MGS Arnoldi: when $\dim_{\mathbb{K}} \mathcal{K}_j(A, v) = j$
($j \ge 1$), every nonzero eigenvector of `arnoldiH A v j` has a nonzero $(j - 1)$-th coordinate. -/
theorem arnoldiH_eigenvector_last_ne_zero {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} {v : EuclideanSpace 𝕜 I} {j : ℕ} (hj : 1 ≤ j)
    (hdim : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v j) = j)
    {u : Fin j → 𝕜} {μ : 𝕜} (heig : arnoldiH A v j *ᵥ u = μ • u) (hu : u ≠ 0) :
    u ⟨j - 1, Nat.sub_lt hj Nat.one_pos⟩ ≠ 0 := by
  refine (isUpperHessenberg_arnoldiH A v j).eigenvector_last_ne_zero hj ?_ heig hu
  intro r hr
  rw [arnoldiH_apply_subdiag A v rfl, RCLike.ofReal_ne_zero]
  exact (arnoldiSubdiag_pos_of_lt hdim hr).ne'

end UnreducedHessenberg

/-! ### 6. Concrete Finite-Dimensional Benchmark & Sharpness Witnesses -/

section Witnesses

/-- Concrete $2 \times 2$ cyclic-shift witness over any `RCLike` scalar field `𝕜`: starting from
$e_0 = (1, 0)^\top$, step $j = 1$ realizes strict continuation (`arnoldiSubdiag A v 0 = 1 > 0` and
$\dim_{\mathbb{K}} \mathcal{K}_2(A, v) = 2$), while step $j = 2$ realizes exact invariant-subspace
breakdown (`arnoldiSubdiag A v 1 = 0` and $A Q_2 = Q_2 H_2$). -/
theorem exists_arnoldi_continuation_and_breakdown_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A : Matrix (Fin 2) (Fin 2) 𝕜) (v : EuclideanSpace 𝕜 (Fin 2)),
      arnoldiSubdiag A v 0 = 1 ∧
      Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 ∧
      arnoldiSubdiag A v 1 = 0 ∧
      A * arnoldiQ A v 2 = arnoldiQ A v 2 * arnoldiH A v 2 := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(0 : 𝕜), 1], ![1, 0]]
  let v : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [v, EuclideanSpace.single] at h0
  have hq0 : arnoldiVec A v 0 = v := by simp [hv_norm]
  have hAq0 : A.toEuclideanLin v = e1 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, v, e1, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hres0 : arnoldiRes A v 0 = e1 := by
    rw [arnoldiRes_def]
    have hcoeff0 : InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin 1 ↦ arnoldiVec A v s)
        (A.toEuclideanLin (arnoldiVec A v 0)) 0 = 0 := by
      rw [InnerProductSpace.mgsCoeff_def]
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      rw [h0, InnerProductSpace.mgsRes_zero, Fin.val_zero, hq0, hAq0]
      simp [v, e1, PiLp.inner_apply, EuclideanSpace.single]
    rw [InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one, hcoeff0, zero_smul, sub_zero,
      hq0, hAq0]
  have hsub0 : arnoldiSubdiag A v 0 = 1 := by
    rw [arnoldiSubdiag_def, hres0, he1_norm]
  have hq1 : arnoldiVec A v 1 = e1 := by
    rw [arnoldiVec_succ, hsub0, hres0]
    simp
  have hdim2 : Module.finrank 𝕜 (Module.End.krylovSubspace A.toEuclideanLin v 2) = 2 := by
    rw [finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero (by decide)]
    refine ⟨hv_ne, fun r hr ↦ ?_⟩
    have hr0 : r = 0 := by omega
    rw [hr0, hsub0]
    exact one_ne_zero
  have hAe1 : A.toEuclideanLin e1 = v := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp [A, v, e1, toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hres1 : arnoldiRes A v 1 = 0 := by
    have horth := orthonormal_arnoldiVec hdim2
    rw [arnoldiRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_two,
      InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth.2 _ 0,
      InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth.2 _ 1]
    simp only [Fin.val_zero, Fin.val_one, hq0, hq1, hAe1]
    have hv_inner : inner 𝕜 v v = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    have hv1_inner : inner 𝕜 e1 v = 0 := by
      simp [v, e1, PiLp.inner_apply, EuclideanSpace.single]
    rw [hv_inner, hv1_inner, one_smul, zero_smul, add_zero, sub_self]
  have hsub1 : arnoldiSubdiag A v 1 = 0 := arnoldiSubdiag_eq_zero_iff.mpr hres1
  exact ⟨A, v, hsub0, hdim2, hsub1,
    (arnoldiSubdiag_eq_zero_iff_mul_arnoldiQ_eq (by decide) hdim2).mp hsub1⟩

/-- Sharpness witness for `Matrix.IsUpperHessenberg.eigenvector_last_ne_zero` on `Fin 3` over any
field `K`: there exists a $3 \times 3$ upper-Hessenberg matrix $H$ with nonzero first subdiagonal
entry $H_{1, 0} = 1 \ne 0$ and a single zero subdiagonal entry $H_{2, 1} = 0$ admitting an
eigenvector $u \ne 0$ ($H u = 1 \cdot u$) whose final coordinate vanishes ($u_2 = 0$). -/
theorem exists_isUpperHessenberg_eigenvector_last_eq_zero_fin_three (K : Type*) [Field K] :
    ∃ (H : Matrix (Fin 3) (Fin 3) K) (u : Fin 3 → K),
      H.IsUpperHessenberg ∧ H 1 0 ≠ 0 ∧ H 2 1 = 0 ∧ u ≠ 0 ∧ H *ᵥ u = (1 : K) • u ∧ u 2 = 0 := by
  let H : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![(0 : K), 1, 2], ![1, 0, 3], ![0, 0, 4]]
  let u : Fin 3 → K := ![(1 : K), 1, 0]
  refine ⟨H, u, ?_, by simp [H], by simp [H], ?_, ?_, rfl⟩
  · rw [isUpperHessenberg_fin_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [H]
  · intro hu0
    have h0 : u 0 = 0 := congr_fun hu0 0
    exact one_ne_zero h0
  · ext i
    fin_cases i <;> simp [H, u, mulVec, dotProduct, Fin.sum_univ_three]

end Witnesses

end Matrix
