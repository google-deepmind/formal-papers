module

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix Modified Gram–Schmidt QR, Power Iteration, and Orthogonal Subspace Iteration

Reusable numerical linear algebra infrastructure for constructive Modified Gram–Schmidt (MGS)
thin QR factorization, normalized single-vector power iteration, and orthogonal subspace iteration
over `RCLike` fields (`ℝ` and `ℂ`) and `ℝ`:

1. **Matrix Modified Gram–Schmidt thin QR (`Matrix.mgsPaddedCol`, `Matrix.mgsColVec`,
   `Matrix.mgsColRes`, `Matrix.mgsQRQ`, `Matrix.mgsQRR`)**: recursive column orthogonalization
   via `InnerProductSpace.mgsFinalRes` and `InnerProductSpace.mgsCoeff`, unconditional factorization
   `W = mgsQRQ W * mgsQRR W` with upper-triangular `mgsQRR W` and nonnegative diagonal entries,
   exact coincidence with `InnerProductSpace.gramSchmidtNormed`, column orthonormality
   `(mgsQRQ W)ᴴ * mgsQRQ W = 1`, invertibility of `mgsQRR W`, and column-span / range equality
   under full column rank (`Function.Injective W.mulVec`), plus exact preservation
   (`mgsQRQ W = W`, `mgsQRR W = 1`) when `Wᴴ * W = 1`.
2. **Normalized single-vector power iteration (`Matrix.powerIter`)**: ray identity
   `v^(t) = ‖A^t v₀‖⁻¹ • A^t v₀` whenever `A^t v₀ ≠ 0`, quantitative
   `(μ_sub / ‖μ i₀‖) ^ t` `sin θ` convergence bound for any matrix admitting an orthonormal
   eigenbasis with `μ i₀ ≠ 0` and `⟨b i₀, v₀⟩ ≠ 0`, and geometric convergence of both
   `Real.sin (Submodule.vecAngle 𝕜 v^(t) (b i₀))` and the phase-aligned eigenvector error when
   `μ_sub < ‖μ i₀‖`.
3. **Orthogonal subspace iteration (`Matrix.subspaceIter`)**: positive definiteness and full
   column rank preservation under `G = 1 + η • (Xᵀ * X) ^ q`, invariant-subspace preservation and
   diagonal-eigenvalue fixed-point exactness, one-step Rayleigh trace ascent
   `(W₀ᵀ * G * W₀).trace ≤ ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace` for
   real positive semidefinite `G` with `Function.Injective (G * W₀).mulVec`, and explicit
   `Fin 2` witnesses for strict ascent, MGS QR, indefinite descent, and non-leading eigenvector
   stagnation.

## Main declarations

- `Matrix.mgsPaddedCol`, `Matrix.mgsColVec`, `Matrix.mgsColRes`, `Matrix.mgsQRQ`, `Matrix.mgsQRR`,
  `Matrix.mgsQR_eq_mul`, `Matrix.isUpperTriangular_mgsQRR`, `Matrix.mgsQRR_diag_nonneg`,
  `Matrix.mgsColVec_eq_gramSchmidtNormed`, `Matrix.mgsQRR_diag_pos`, `Matrix.isUnit_mgsQRR`,
  `Matrix.orthonormal_mgsColVec`, `Matrix.conjTranspose_mgsQRQ_mul_self`,
  `Matrix.mgsQRQ_isUnitaryCols`, `Matrix.mgsQRQ_isOrthonormalCols`,
  `Matrix.conjTranspose_mgsQRQ_mul_eq_mgsQRR`, `Matrix.span_mgsColVec_eq`,
  `Matrix.range_mgsQRQ_eq`, `Matrix.mgsQR_self_of_isUnitaryCols`,
  `Matrix.mgsQRQ_self_of_isOrthonormalCols`.
- `Matrix.powerIter`, `Matrix.powerIter_eq_smul_pow`, `Matrix.powerIter_eq_inv_norm_smul_pow`,
  `Matrix.norm_powerIter_eq_one`, `Matrix.sin_vecAngle_powerIter_le`,
  `Matrix.tendsto_sin_vecAngle_powerIter_zero`,
  `Matrix.tendsto_powerIter_sub_phase_eigenvector_zero`.
- `Matrix.subspaceIter`, `Matrix.posDef_one_add_smul_transpose_mul_self_pow`,
  `Matrix.IsOrthonormalCols.mulVec_injective_of_posDef`, `Matrix.subspaceIter_isOrthonormalCols`,
  `Matrix.subspaceIter_one_eq_mul_of_invariant`, `Matrix.subspaceIter_one_eq_self_of_diagonal`,
  `Matrix.subspaceIter_rayleigh_cauchy_schwarz`, `Matrix.trace_subspaceIter_one_le`,
  `Matrix.exists_subspaceIter_strict_ascent_and_mgsQR_fin_two`,
  `Matrix.exists_subspaceIter_indefinite_descent_fin_two`,
  `Matrix.exists_subspaceIter_trailing_stagnation_fin_two`.

## References

* Doulaye Dembélé, *A Power Method for Computing Singular Value Decomposition*, arXiv:2410.23999
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

/-! ### 1. Constructive Matrix Modified Gram–Schmidt Thin QR Factorization -/

section MGSQR

variable {m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Zero-padded Euclidean column sequence `(w_c)_{c ∈ ℕ}` in `EuclideanSpace 𝕜 (Fin m)` extracted
from `W : Matrix (Fin m) (Fin n) 𝕜`, taking the `c`-th column for `c < n` and `0` for `c ≥ n`. -/
@[expose]
noncomputable def mgsPaddedCol (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    EuclideanSpace 𝕜 (Fin m) :=
  if h : c < n then WithLp.toLp 2 (fun i : Fin m ↦ W i ⟨c, h⟩) else 0

/-- Definitional expansion of `Matrix.mgsPaddedCol`. -/
theorem mgsPaddedCol_def (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    mgsPaddedCol W c =
      if h : c < n then WithLp.toLp 2 (fun i : Fin m ↦ W i ⟨c, h⟩) else 0 := rfl

/-- Evaluation of `Matrix.mgsPaddedCol W c` at valid column indices `c < n`. -/
theorem mgsPaddedCol_of_lt (W : Matrix (Fin m) (Fin n) 𝕜) {c : ℕ} (hc : c < n) :
    mgsPaddedCol W c = WithLp.toLp 2 (fun i : Fin m ↦ W i ⟨c, hc⟩) := by
  simp [mgsPaddedCol, hc]

/-- Constructive Modified Gram–Schmidt column vectors `(q_c)_{c ∈ ℕ}` in `EuclideanSpace 𝕜 (Fin m)`
generated from the columns of `W : Matrix (Fin m) (Fin n) 𝕜`. -/
@[expose]
noncomputable def mgsColVec (W : Matrix (Fin m) (Fin n) 𝕜) :
    ℕ → EuclideanSpace 𝕜 (Fin m)
  | c =>
    let res := InnerProductSpace.mgsFinalRes 𝕜
      (fun i : Fin c ↦ mgsColVec W i) (mgsPaddedCol W c)
    (‖res‖ : 𝕜)⁻¹ • res
termination_by c => c
decreasing_by exact i.isLt

/-- Unnormalized Modified Gram–Schmidt column residual `r_c` at column index `c : ℕ` for
`W : Matrix (Fin m) (Fin n) 𝕜`. -/
@[expose]
noncomputable def mgsColRes (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    EuclideanSpace 𝕜 (Fin m) :=
  InnerProductSpace.mgsFinalRes 𝕜 (fun i : Fin c ↦ mgsColVec W i) (mgsPaddedCol W c)

/-- Definitional expansion of `Matrix.mgsColRes`. -/
theorem mgsColRes_def (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    mgsColRes W c =
      InnerProductSpace.mgsFinalRes 𝕜 (fun i : Fin c ↦ mgsColVec W i) (mgsPaddedCol W c) := rfl

/-- Normalization relation `mgsColVec W c = ‖mgsColRes W c‖⁻¹ • mgsColRes W c`. -/
theorem mgsColVec_eq_inv_norm_smul_mgsColRes (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    mgsColVec W c = (‖mgsColRes W c‖ : 𝕜)⁻¹ • mgsColRes W c := by
  rw [mgsColVec]
  rfl

private lemma norm_mgsColRes_smul_mgsColVec (W : Matrix (Fin m) (Fin n) 𝕜) (c : ℕ) :
    (‖mgsColRes W c‖ : 𝕜) • mgsColVec W c = mgsColRes W c := by
  rw [mgsColVec_eq_inv_norm_smul_mgsColRes]
  rcases eq_or_ne (mgsColRes W c) 0 with h0 | hne
  · simp [h0]
  · exact smul_inv_smul₀ (RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne)) _

/-- Constructive Modified Gram–Schmidt thin `Q` factor `mgsQRQ W : Matrix (Fin m) (Fin n) 𝕜`
whose columns are the first `n` MGS vectors `mgsColVec W 0, ..., mgsColVec W (n - 1)`. -/
@[expose]
noncomputable def mgsQRQ (W : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun (i : Fin m) (c : Fin n) ↦ (mgsColVec W c).ofLp i

/-- Definitional expansion of `Matrix.mgsQRQ`. -/
theorem mgsQRQ_def (W : Matrix (Fin m) (Fin n) 𝕜) :
    mgsQRQ W = Matrix.of fun (i : Fin m) (c : Fin n) ↦ (mgsColVec W c).ofLp i := rfl

/-- Entrywise evaluation of `Matrix.mgsQRQ`. -/
@[simp, grind =]
theorem mgsQRQ_apply (W : Matrix (Fin m) (Fin n) 𝕜) (i : Fin m) (c : Fin n) :
    mgsQRQ W i c = (mgsColVec W c).ofLp i := rfl

/-- Constructive Modified Gram–Schmidt upper-triangular factor
`mgsQRR W : Matrix (Fin n) (Fin n) 𝕜` storing the MGS projection coefficients above the diagonal
and `‖mgsColRes W j‖` on the diagonal. -/
@[expose]
noncomputable def mgsQRR (W : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) < (j : ℕ) then
      InnerProductSpace.mgsCoeff 𝕜 (fun k : Fin (j : ℕ) ↦ mgsColVec W k)
        (mgsPaddedCol W j) ⟨i, h⟩
    else if (i : ℕ) = (j : ℕ) then (‖mgsColRes W j‖ : 𝕜)
    else 0

/-- Definitional expansion of `Matrix.mgsQRR`. -/
theorem mgsQRR_def (W : Matrix (Fin m) (Fin n) 𝕜) :
    mgsQRR W = Matrix.of fun (i j : Fin n) ↦
      if h : (i : ℕ) < (j : ℕ) then
        InnerProductSpace.mgsCoeff 𝕜 (fun k : Fin (j : ℕ) ↦ mgsColVec W k)
          (mgsPaddedCol W j) ⟨i, h⟩
      else if (i : ℕ) = (j : ℕ) then (‖mgsColRes W j‖ : 𝕜)
      else 0 := rfl

/-- Entrywise expansion of `Matrix.mgsQRR`. -/
theorem mgsQRR_apply (W : Matrix (Fin m) (Fin n) 𝕜) (i j : Fin n) :
    mgsQRR W i j =
      if h : (i : ℕ) < (j : ℕ) then
        InnerProductSpace.mgsCoeff 𝕜 (fun k : Fin (j : ℕ) ↦ mgsColVec W k)
          (mgsPaddedCol W j) ⟨i, h⟩
      else if (i : ℕ) = (j : ℕ) then (‖mgsColRes W j‖ : 𝕜)
      else 0 := rfl

/-- Diagonal entries of `Matrix.mgsQRR W` equal the norms of the MGS column residuals. -/
@[simp, grind =]
theorem mgsQRR_apply_diag (W : Matrix (Fin m) (Fin n) 𝕜) (j : Fin n) :
    mgsQRR W j j = (‖mgsColRes W j‖ : 𝕜) := by
  simp [mgsQRR_apply]

/-- Strictly upper-triangular entries of `Matrix.mgsQRR W` (`i < j`) equal the MGS projection
coefficients against prior orthonormalized columns. -/
theorem mgsQRR_apply_of_lt (W : Matrix (Fin m) (Fin n) 𝕜) {i j : Fin n} (hij : i < j) :
    mgsQRR W i j =
      InnerProductSpace.mgsCoeff 𝕜 (fun k : Fin (j : ℕ) ↦ mgsColVec W k)
        (mgsPaddedCol W j) ⟨i, hij⟩ := by
  simp [mgsQRR_apply, Fin.lt_def.mp hij]

/-- `Matrix.mgsQRR W` is unconditionally upper triangular. -/
theorem isUpperTriangular_mgsQRR (W : Matrix (Fin m) (Fin n) 𝕜) :
    (mgsQRR W).IsUpperTriangular := by
  intro i j hij
  have h1 : ¬ (i : ℕ) < (j : ℕ) := Nat.not_lt.mpr (Fin.lt_def.mp hij).le
  have h2 : (i : ℕ) ≠ (j : ℕ) := (Fin.lt_def.mp hij).ne'
  simp [mgsQRR_apply, h1, h2]

/-- Every diagonal entry of `Matrix.mgsQRR W` is a nonnegative real number. -/
theorem mgsQRR_diag_nonneg (W : Matrix (Fin m) (Fin n) 𝕜) (j : Fin n) :
    0 ≤ (mgsQRR W j j : 𝕜) := by
  rw [mgsQRR_apply_diag]
  exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)

/-- Unconditional algebraic QR factorization `W = mgsQRQ W * mgsQRR W`. -/
theorem mgsQR_eq_mul (W : Matrix (Fin m) (Fin n) 𝕜) :
    W = mgsQRQ W * mgsQRR W := by
  ext r j
  have hexp : mgsPaddedCol W j =
      ∑ k : Fin (j : ℕ),
        InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (j : ℕ) ↦ mgsColVec W s)
          (mgsPaddedCol W j) k • mgsColVec W k + mgsColRes W j := by
    rw [mgsColRes_def]
    exact InnerProductSpace.eq_sum_mgsCoeff_smul_add_mgsFinalRes 𝕜
      (fun s : Fin (j : ℕ) ↦ mgsColVec W s) (mgsPaddedCol W j)
  have hcol : (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜) (mgsPaddedCol W j)) r = W r j := by
    simp [mgsPaddedCol_of_lt W j.isLt]
  rw [← hcol, hexp, ← norm_mgsColRes_smul_mgsColVec W j]
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mul_apply, mgsQRQ_apply]
  change (∑ k : Fin (j : ℕ),
      InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (j : ℕ) ↦ mgsColVec W s)
        (mgsPaddedCol W j) k * (mgsColVec W k).ofLp r) +
      (‖mgsColRes W j‖ : 𝕜) * (mgsColVec W j).ofLp r =
    ∑ i : Fin n, (mgsColVec W i).ofLp r * mgsQRR W i j
  have hsum_cast :
      (∑ k : Fin (j : ℕ),
        InnerProductSpace.mgsCoeff 𝕜 (fun s : Fin (j : ℕ) ↦ mgsColVec W s)
          (mgsPaddedCol W j) k * (mgsColVec W k).ofLp r) +
        (‖mgsColRes W j‖ : 𝕜) * (mgsColVec W j).ofLp r =
      ∑ i : Fin ((j : ℕ) + 1),
        (mgsColVec W (Fin.castLE j.isLt i)).ofLp r *
          mgsQRR W (Fin.castLE j.isLt i) j := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : (Fin.castLE j.isLt k.castSucc : Fin n) < j := by simp [Fin.lt_def]
      have hidx : (⟨((Fin.castLE j.isLt k.castSucc : Fin n) : ℕ), hk⟩ : Fin (j : ℕ)) = k :=
        Fin.ext rfl
      have hval : ((Fin.castLE j.isLt k.castSucc : Fin n) : ℕ) = (k : ℕ) := rfl
      rw [mgsQRR_apply_of_lt W hk, hidx, hval, mul_comm]
    · have hlast : Fin.castLE j.isLt (Fin.last (j : ℕ)) = j := Fin.ext rfl
      rw [hlast, mgsQRR_apply_diag, mul_comm]
  rw [hsum_cast]
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.map ⟨Fin.castLE j.isLt, Fin.castLE_injective j.isLt⟩)
    (Finset.subset_univ _)]
  · simp [Finset.sum_map]
  · intro i _ hi
    have hji : j < i := by
      rw [Finset.mem_map] at hi
      push Not at hi
      by_contra hle
      exact hi ⟨i.val, Nat.lt_succ_of_le (not_lt.mp hle)⟩ (Finset.mem_univ _) (Fin.ext rfl)
    rw [isUpperTriangular_mgsQRR W hji, mul_zero]

private lemma eq_zero_of_mem_span_of_inner_eq_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {k : ℕ} {q : Fin k → E} {d : E}
    (hd : d ∈ Submodule.span 𝕜 (Set.range q)) (horth : ∀ s : Fin k, inner 𝕜 (q s) d = 0) :
    d = 0 := by
  have hall : ∀ x ∈ Submodule.span 𝕜 (Set.range q), inner 𝕜 x d = 0 := fun x hx ↦
    Submodule.span_induction (fun _ hmem ↦ by rcases hmem with ⟨s, rfl⟩; exact horth s)
      (inner_zero_left d)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hx
  exact inner_self_eq_zero.mp (hall d hd)

private lemma linearIndependent_mgsPaddedCol_of_injective {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) {c : ℕ} (hc : c < n) :
    LinearIndependent 𝕜 (mgsPaddedCol W ∘ ((↑) : Set.Iic c → ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  let y : Fin n → 𝕜 := fun j ↦
    if hj : (j : ℕ) ≤ c then g ⟨(j : ℕ), hj⟩ else 0
  have hWy : W *ᵥ y = 0 := by
    ext r
    have hr := congr_arg (fun v : EuclideanSpace 𝕜 (Fin m) ↦ v.ofLp r) hg
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at hr
    have hsum_ofLp :
        (∑ s : Set.Iic c, g s • (mgsPaddedCol W ∘ ((↑) : Set.Iic c → ℕ)) s).ofLp r =
          ∑ s : Set.Iic c, g s * (mgsPaddedCol W s).ofLp r := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Function.comp_apply]
    rw [hsum_ofLp] at hr
    change ∑ j : Fin n, W r j * y j = 0
    rw [← hr]
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ c)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (congrArg Subtype.val hab))
        (fun s _ ↦ ⟨⟨s.val, Nat.lt_of_le_of_lt s.property hc⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.property⟩, Subtype.ext rfl⟩)
        fun j hj ↦ ?_
      have hjc : (j : ℕ) ≤ c := (Finset.mem_filter.mp hj).2
      have hjn : (j : ℕ) < n := j.isLt
      simp [y, hjc, mgsPaddedCol_of_lt W hjn, mul_comm]
    · intro j _ hj
      have hnot : ¬ (j : ℕ) ≤ c := by simpa using hj
      simp [y, hnot]
  have hy0 : y = 0 := hW (hWy.trans (mulVec_zero W).symm)
  have hi_le : (i : ℕ) ≤ c := i.property
  have hiy : y ⟨(i : ℕ), Nat.lt_of_le_of_lt hi_le hc⟩ = 0 :=
    congrFun hy0 ⟨(i : ℕ), Nat.lt_of_le_of_lt hi_le hc⟩
  dsimp only [y] at hiy
  rw [dite_eq_left hi_le] at hiy
  exact hiy

private lemma mgsColRes_and_mgsColVec_eq_gramSchmidt {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    ∀ c < n,
      mgsColRes W c = InnerProductSpace.gramSchmidt 𝕜 (mgsPaddedCol W) c ∧
      0 < ‖mgsColRes W c‖ ∧
      mgsColVec W c = InnerProductSpace.gramSchmidtNormed 𝕜 (mgsPaddedCol W) c := by
  set u := mgsPaddedCol W
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc
    have heq : ∀ i < c,
        mgsColVec W i = InnerProductSpace.gramSchmidtNormed 𝕜 u i :=
      fun i hi ↦ (ih i hi (hi.trans hc)).2.2
    have horth : Orthonormal 𝕜 (fun i : Fin c ↦ mgsColVec W i) := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · dsimp only
        rw [heq i i.isLt]
        exact InnerProductSpace.gramSchmidtNormed_unit_length_coe (𝕜 := 𝕜) (f := u) (i : ℕ)
          (linearIndependent_mgsPaddedCol_of_injective hW (i.isLt.trans hc))
      · dsimp only
        rw [heq i i.isLt, heq j j.isLt, InnerProductSpace.gramSchmidtNormed,
          InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
          InnerProductSpace.gramSchmidt_orthogonal 𝕜 u (Fin.val_ne_of_ne hij),
          mul_zero, mul_zero]
    have hspan_q_gs :
        Submodule.span 𝕜 (Set.range fun i : Fin c ↦ mgsColVec W i) =
          Submodule.span 𝕜 (InnerProductSpace.gramSchmidt 𝕜 u '' Set.Iio c) := by
      have hrange : (Set.range fun i : Fin c ↦ mgsColVec W i) =
          InnerProductSpace.gramSchmidtNormed 𝕜 u '' Set.Iio c := by
        ext x
        simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, (heq i i.isLt).symm.trans hi⟩,
          fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, (heq i hi).trans hx⟩⟩
      rw [hrange, InnerProductSpace.span_gramSchmidtNormed]
    have hmem_res : u c - mgsColRes W c ∈
        Submodule.span 𝕜 (Set.range fun i : Fin c ↦ mgsColVec W i) := by
      rw [mgsColRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum 𝕜, sub_sub_cancel]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hmem_gs : u c - InnerProductSpace.gramSchmidt 𝕜 u c ∈
        Submodule.span 𝕜 (Set.range fun i : Fin c ↦ mgsColVec W i) := by
      rw [hspan_q_gs, InnerProductSpace.gramSchmidt_def 𝕜 u c, sub_sub_cancel]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_Iio.mp hi, rfl⟩)
    have hd_mem : mgsColRes W c - InnerProductSpace.gramSchmidt 𝕜 u c ∈
        Submodule.span 𝕜 (Set.range fun i : Fin c ↦ mgsColVec W i) := by
      have hsub := sub_mem hmem_gs hmem_res
      convert hsub using 1
      abel
    have hd_orth : ∀ i : Fin c,
        inner 𝕜 (mgsColVec W i) (mgsColRes W c - InnerProductSpace.gramSchmidt 𝕜 u c) = 0 := by
      intro i
      rw [inner_sub_right, mgsColRes_def, InnerProductSpace.inner_mgsFinalRes_eq_zero horth _ i,
        heq i i.isLt, InnerProductSpace.gramSchmidtNormed, inner_smul_left,
        InnerProductSpace.gramSchmidt_orthogonal 𝕜 u i.isLt.ne, mul_zero, sub_zero]
    have hres_eq : mgsColRes W c = InnerProductSpace.gramSchmidt 𝕜 u c :=
      sub_eq_zero.mp (eq_zero_of_mem_span_of_inner_eq_zero' hd_mem hd_orth)
    have hgs_ne : InnerProductSpace.gramSchmidt 𝕜 u c ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero_coe c
        (linearIndependent_mgsPaddedCol_of_injective hW hc)
    have hnorm_pos : 0 < ‖mgsColRes W c‖ := by
      rw [hres_eq]
      exact norm_pos_iff.mpr hgs_ne
    have hvec_eq : mgsColVec W c = InnerProductSpace.gramSchmidtNormed 𝕜 u c := by
      rw [mgsColVec_eq_inv_norm_smul_mgsColRes, hres_eq, InnerProductSpace.gramSchmidtNormed]
    exact ⟨hres_eq, hnorm_pos, hvec_eq⟩

/-- When `W : Matrix (Fin m) (Fin n) 𝕜` has full column rank (`Function.Injective W.mulVec`), each
MGS column vector `mgsColVec W c` (`c < n`) coincides with the normalized Gram–Schmidt vector of
the columns of `W`. -/
theorem mgsColVec_eq_gramSchmidtNormed {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) {c : ℕ} (hc : c < n) :
    mgsColVec W c =
      InnerProductSpace.gramSchmidtNormed 𝕜
        (fun k ↦ if h : k < n then WithLp.toLp 2 (fun i : Fin m ↦ W i ⟨k, h⟩) else 0) c :=
  (mgsColRes_and_mgsColVec_eq_gramSchmidt hW c hc).2.2

/-- When `W` has full column rank, every diagonal entry `mgsQRR W j j` is strictly positive. -/
theorem mgsQRR_diag_pos {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) (j : Fin n) :
    0 < (mgsQRR W j j : 𝕜) := by
  rw [mgsQRR_apply_diag]
  exact RCLike.ofReal_pos.mpr (mgsColRes_and_mgsColVec_eq_gramSchmidt hW j j.isLt).2.1

/-- When `W` has full column rank, `mgsQRR W` is invertible (`IsUnit (mgsQRR W)`). -/
theorem isUnit_mgsQRR {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    IsUnit (mgsQRR W) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_mgsQRR W), Finset.prod_ne_zero_iff]
  intro j _
  have hpos := mgsQRR_diag_pos hW j
  intro h0
  rw [h0] at hpos
  exact lt_irrefl (0 : 𝕜) hpos

/-- When `W` has full column rank, the first `n` MGS vectors form an orthonormal family in
`EuclideanSpace 𝕜 (Fin m)`. -/
theorem orthonormal_mgsColVec {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    Orthonormal 𝕜 (fun c : Fin n ↦ mgsColVec W c) := by
  refine ⟨fun c ↦ ?_, fun {a b} hab ↦ ?_⟩
  · dsimp only
    rw [(mgsColRes_and_mgsColVec_eq_gramSchmidt hW c c.isLt).2.2]
    exact InnerProductSpace.gramSchmidtNormed_unit_length_coe (𝕜 := 𝕜) (f := mgsPaddedCol W)
      (c : ℕ) (linearIndependent_mgsPaddedCol_of_injective hW c.isLt)
  · dsimp only
    rw [(mgsColRes_and_mgsColVec_eq_gramSchmidt hW a a.isLt).2.2,
      (mgsColRes_and_mgsColVec_eq_gramSchmidt hW b b.isLt).2.2,
      InnerProductSpace.gramSchmidtNormed, InnerProductSpace.gramSchmidtNormed,
      inner_smul_left, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal 𝕜 (mgsPaddedCol W) (Fin.val_ne_of_ne hab),
      mul_zero, mul_zero]

/-- When `W` has full column rank, `mgsQRQ W` has unitary (orthonormal) columns:
`(mgsQRQ W)ᴴ * mgsQRQ W = 1`. -/
theorem conjTranspose_mgsQRQ_mul_self {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    (mgsQRQ W)ᴴ * mgsQRQ W = 1 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_mgsColVec hW)
  ext a b
  have hcol := inner_matrix_col_col (𝕜 := 𝕜) (mgsQRQ W) (mgsQRQ W) a b
  have ha : WithLp.toLp 2 ((mgsQRQ W)ᵀ a) = mgsColVec W a := by ext i; rfl
  have hb : WithLp.toLp 2 ((mgsQRQ W)ᵀ b) = mgsColVec W b := by ext i; rfl
  rw [ha, hb, horth a b] at hcol
  simpa [Matrix.one_apply] using hcol.symm

/-- When `W : Matrix (Fin m) (Fin n) 𝕜` has full column rank, `mgsQRQ W` satisfies
`Matrix.IsUnitaryCols`. -/
theorem mgsQRQ_isUnitaryCols {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    (mgsQRQ W).IsUnitaryCols :=
  Matrix.isUnitaryCols_iff.mpr (conjTranspose_mgsQRQ_mul_self hW)

/-- Over `ℝ`, when `W : Matrix (Fin m) (Fin n) ℝ` has full column rank, `mgsQRQ W` satisfies
`Matrix.IsOrthonormalCols` (`(mgsQRQ W)ᵀ * mgsQRQ W = 1`). -/
theorem mgsQRQ_isOrthonormalCols {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : Function.Injective W.mulVec) :
    (mgsQRQ W).IsOrthonormalCols := by
  simpa [Matrix.isOrthonormalCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mgsQRQ_mul_self hW

/-- When `W` has full column rank, `(mgsQRQ W)ᴴ * W = mgsQRR W`. -/
theorem conjTranspose_mgsQRQ_mul_eq_mgsQRR {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    (mgsQRQ W)ᴴ * W = mgsQRR W := by
  conv_lhs => enter [2]; rw [mgsQR_eq_mul W]
  rw [← Matrix.mul_assoc, conjTranspose_mgsQRQ_mul_self hW, Matrix.one_mul]

/-- When `W` has full column rank, the MGS vectors `(mgsColVec W c)_{c < n}` span the same
subspace of `EuclideanSpace 𝕜 (Fin m)` as the columns of `W`. -/
theorem span_mgsColVec_eq {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    Submodule.span 𝕜 (Set.range fun c : Fin n ↦ mgsColVec W c) =
      Submodule.span 𝕜 (Set.range fun c : Fin n ↦ mgsPaddedCol W c) := by
  have hQrange : (Set.range fun c : Fin n ↦ mgsColVec W c) =
      InnerProductSpace.gramSchmidtNormed 𝕜 (mgsPaddedCol W) '' Set.Iio n := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, c.isLt,
        ((mgsColRes_and_mgsColVec_eq_gramSchmidt hW c c.isLt).2.2).symm.trans hc⟩,
      fun ⟨c, hc, hx⟩ ↦ ⟨⟨c, hc⟩,
        ((mgsColRes_and_mgsColVec_eq_gramSchmidt hW c hc).2.2).trans hx⟩⟩
  have hWrange : (Set.range fun c : Fin n ↦ mgsPaddedCol W c) = mgsPaddedCol W '' Set.Iio n := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, c.isLt, hc⟩, fun ⟨c, hc, hx⟩ ↦ ⟨⟨c, hc⟩, hx⟩⟩
  rw [hQrange, hWrange, InnerProductSpace.span_gramSchmidtNormed,
    InnerProductSpace.span_gramSchmidt_Iio]

/-- When `W` has full column rank, `LinearMap.range (mgsQRQ W).mulVecLin =
LinearMap.range W.mulVecLin`. -/
theorem range_mgsQRQ_eq {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : Function.Injective W.mulVec) :
    LinearMap.range (mgsQRQ W).mulVecLin = LinearMap.range W.mulVecLin := by
  let R := mgsQRR W
  have hR : IsUnit R := isUnit_mgsQRR hW
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hQR : W = mgsQRQ W * R := mgsQR_eq_mul W
  conv_rhs => rw [hQR]
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hRsurj : Function.Surjective R.mulVecLin := fun v ↦
    ⟨R⁻¹ *ᵥ v, by
      change R *ᵥ (R⁻¹ *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hRdet, Matrix.one_mulVec]⟩
  rw [LinearMap.range_eq_top.mpr hRsurj, Submodule.map_top]

/-- Orthonormal-column preservation: if `Wᴴ * W = 1`, then `mgsQRQ W = W` and `mgsQRR W = 1`. -/
theorem mgsQR_self_of_isUnitaryCols {W : Matrix (Fin m) (Fin n) 𝕜}
    (hW : W.IsUnitaryCols) :
    mgsQRQ W = W ∧ mgsQRR W = 1 := by
  have hinj : Function.Injective W.mulVec := hW.mulVec_injective
  have hQ_orth : (mgsQRQ W).IsUnitaryCols := mgsQRQ_isUnitaryCols hinj
  have hR_tri : (mgsQRR W).IsUpperTriangular := isUpperTriangular_mgsQRR W
  have hR_pos : ∀ j, 0 < mgsQRR W j j := mgsQRR_diag_pos hinj
  have hone_tri : (1 : Matrix (Fin n) (Fin n) 𝕜).IsUpperTriangular := blockTriangular_one
  have hone_pos : ∀ j : Fin n, 0 < (1 : Matrix (Fin n) (Fin n) 𝕜) j j := fun j ↦ by
    rw [Matrix.one_apply_eq]
    exact zero_lt_one
  have hR_one : mgsQRR W = 1 :=
    (Matrix.thin_qr_unique hQ_orth hR_tri hR_pos (mgsQR_eq_mul W)
      hW hone_tri hone_pos (Matrix.mul_one W).symm).2
  have hQ_eq : mgsQRQ W = W := by
    have hmul := mgsQR_eq_mul W
    rw [hR_one, Matrix.mul_one] at hmul
    exact hmul.symm
  exact ⟨hQ_eq, hR_one⟩

/-- Real orthonormal-column preservation: if `Wᵀ * W = 1`, then `mgsQRQ W = W` and
`mgsQRR W = 1`. -/
theorem mgsQRQ_self_of_isOrthonormalCols {W : Matrix (Fin m) (Fin n) ℝ}
    (hW : W.IsOrthonormalCols) :
    mgsQRQ W = W ∧ mgsQRR W = 1 :=
  mgsQR_self_of_isUnitaryCols (Matrix.isUnitaryCols_iff.mpr <| by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isOrthonormalCols_iff.mp hW)

end MGSQR

/-! ### 2. Normalized Single-Vector Power Iteration and Spectral-Ratio Convergence -/

section PowerIteration

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Normalized single-vector power iteration `v^(0) = ‖v₀‖⁻¹ • v₀` and
`v^(t+1) = ‖A v^(t)‖⁻¹ • A v^(t)` in `EuclideanSpace 𝕜 I`. -/
@[expose]
noncomputable def powerIter (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) :
    ℕ → EuclideanSpace 𝕜 I
  | 0 => (‖v₀‖ : 𝕜)⁻¹ • v₀
  | t + 1 =>
    let z := A.toEuclideanLin (powerIter A v₀ t)
    (‖z‖ : 𝕜)⁻¹ • z

/-- Initial normalized power iterate `powerIter A v₀ 0 = (‖v₀‖ : 𝕜)⁻¹ • v₀`. -/
@[simp, grind =]
theorem powerIter_zero (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) :
    powerIter A v₀ 0 = (‖v₀‖ : 𝕜)⁻¹ • v₀ := rfl

/-- Step recurrence `powerIter A v₀ (t + 1) = ‖A v^(t)‖⁻¹ • (A v^(t))`. -/
@[simp, grind =]
theorem powerIter_succ (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    powerIter A v₀ (t + 1) =
      (‖A.toEuclideanLin (powerIter A v₀ t)‖ : 𝕜)⁻¹ • A.toEuclideanLin (powerIter A v₀ t) := rfl

/-- Ray identity: for every `t : ℕ`, `powerIter A v₀ t = (α : 𝕜) • (A ^ t).toEuclideanLin v₀`
for some nonnegative real scalar `α ≥ 0`. -/
theorem powerIter_eq_smul_pow (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    ∃ α : ℝ, 0 ≤ α ∧ powerIter A v₀ t = (α : 𝕜) • (A ^ t).toEuclideanLin v₀ := by
  induction t with
  | zero =>
    refine ⟨‖v₀‖⁻¹, inv_nonneg.mpr (norm_nonneg _), ?_⟩
    simp [powerIter_zero, toEuclideanLin, Matrix.toLpLin_one]
  | succ t ih =>
    rcases ih with ⟨α, hα, hvt⟩
    set z := A.toEuclideanLin (powerIter A v₀ t)
    refine ⟨‖z‖⁻¹ * α, mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hα, ?_⟩
    rw [powerIter_succ]
    change (‖z‖ : 𝕜)⁻¹ • z = ((‖z‖⁻¹ * α : ℝ) : 𝕜) • (A ^ (t + 1)).toEuclideanLin v₀
    have hz : z = (α : 𝕜) • (A ^ (t + 1)).toEuclideanLin v₀ := by
      dsimp only [z]
      rw [hvt, map_smul, pow_succ', toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hz, smul_smul, RCLike.ofReal_mul, RCLike.ofReal_inv]

private lemma pow_mul_ne_zero_of_le {A : Matrix I I 𝕜} {v₀ : EuclideanSpace 𝕜 I} {t k : ℕ}
    (hkt : k ≤ t) (hAt : (A ^ t).toEuclideanLin v₀ ≠ 0) :
    (A ^ k).toEuclideanLin v₀ ≠ 0 := by
  intro hk0
  apply hAt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt
  rw [add_comm, pow_add, toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hk0,
    map_zero]

/-- Whenever `(A ^ t).toEuclideanLin v₀ ≠ 0`, `powerIter A v₀ t` has unit norm `1`. -/
theorem norm_powerIter_eq_one (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) {t : ℕ}
    (hAt : (A ^ t).toEuclideanLin v₀ ≠ 0) :
    ‖powerIter A v₀ t‖ = 1 := by
  induction t with
  | zero =>
    have hv₀ : v₀ ≠ 0 := by simpa [toEuclideanLin, Matrix.toLpLin_one] using hAt
    rw [powerIter_zero, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  | succ t ih =>
    have hprev : ‖powerIter A v₀ t‖ = 1 := ih (pow_mul_ne_zero_of_le (Nat.le_succ t) hAt)
    have hz_ne : A.toEuclideanLin (powerIter A v₀ t) ≠ 0 := by
      rcases powerIter_eq_smul_pow A v₀ t with ⟨α, -, hvt⟩
      intro hz0
      have hα0 : α = 0 := by
        by_contra hne
        have hAt1 : (A ^ (t + 1)).toEuclideanLin v₀ = 0 := by
          have hpow : A.toEuclideanLin ((α : 𝕜) • (A ^ t).toEuclideanLin v₀) = 0 := hvt ▸ hz0
          rw [map_smul] at hpow
          have hpow' : A.toEuclideanLin ((A ^ t).toEuclideanLin v₀) = 0 :=
            (smul_eq_zero.mp hpow).resolve_left (RCLike.ofReal_ne_zero.mpr hne)
          rwa [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, ← pow_succ'] at hpow'
        exact hAt hAt1
      rw [hα0, RCLike.ofReal_zero, zero_smul] at hvt
      rw [hvt, norm_zero] at hprev
      exact zero_ne_one hprev
    rw [powerIter_succ, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]

/-- Exact normalized ray formula: whenever `(A ^ t).toEuclideanLin v₀ ≠ 0`,
`powerIter A v₀ t = (‖(A ^ t).toEuclideanLin v₀‖ : 𝕜)⁻¹ • (A ^ t).toEuclideanLin v₀`. -/
theorem powerIter_eq_inv_norm_smul_pow (A : Matrix I I 𝕜) (v₀ : EuclideanSpace 𝕜 I) {t : ℕ}
    (hAt : (A ^ t).toEuclideanLin v₀ ≠ 0) :
    powerIter A v₀ t =
      (‖(A ^ t).toEuclideanLin v₀‖ : 𝕜)⁻¹ • (A ^ t).toEuclideanLin v₀ := by
  rcases powerIter_eq_smul_pow A v₀ t with ⟨α, hα, hvt⟩
  have hnorm1 := norm_powerIter_eq_one A v₀ hAt
  rw [hvt, norm_smul, RCLike.norm_ofReal, abs_of_nonneg hα] at hnorm1
  have hα_eq : α = ‖(A ^ t).toEuclideanLin v₀‖⁻¹ := eq_inv_of_mul_eq_one_left hnorm1
  rw [hvt, hα_eq, RCLike.ofReal_inv]

omit [DecidableEq I] in
private lemma sin_vecAngle_nonneg_local (x u : EuclideanSpace 𝕜 I) :
    0 ≤ Real.sin (Submodule.vecAngle 𝕜 x u) := by
  rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
  exact Submodule.projectionGap_nonneg _ _

private lemma pow_toEuclideanLin_basis (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) (t : ℕ) (j : I) :
    (A ^ t).toEuclideanLin (b j) = (μ j ^ t) • b j := by
  induction t with
  | zero => simp [toEuclideanLin, Matrix.toLpLin_one]
  | succ t ih =>
    rw [pow_succ', toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change A.toEuclideanLin ((A ^ t).toEuclideanLin (b j)) = _
    rw [ih, map_smul, hAb j, smul_smul, pow_succ]

private lemma pow_apply_expand (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) (v₀ : EuclideanSpace 𝕜 I) (t : ℕ) :
    (A ^ t).toEuclideanLin v₀ = ∑ j : I, (⟪b j, v₀⟫_𝕜 * μ j ^ t) • b j := by
  conv_lhs => rw [← b.sum_repr' v₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, pow_toEuclideanLin_basis A b μ hAb t j, smul_smul]

private lemma pow_apply_ne_zero_of_eigenbasis (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) {v₀ : EuclideanSpace 𝕜 I} {i₀ : I}
    (hμ₀ : μ i₀ ≠ 0) (hc₀ : ⟪b i₀, v₀⟫_𝕜 ≠ 0) (t : ℕ) :
    (A ^ t).toEuclideanLin v₀ ≠ 0 ∧
      ‖⟪b i₀, v₀⟫_𝕜‖ * ‖μ i₀‖ ^ t ≤ ‖(A ^ t).toEuclideanLin v₀‖ := by
  have hexp := pow_apply_expand A b μ hAb v₀ t
  have hnorm_sq : ‖(A ^ t).toEuclideanLin v₀‖ ^ 2 =
      ∑ j : I, ‖⟪b j, v₀⟫_𝕜‖ ^ 2 * ‖μ j‖ ^ (2 * t) := by
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hexp, inner_sum]
    have hinner :
        ∑ k : I, ⟪b j, (⟪b k, v₀⟫_𝕜 * μ k ^ t) • b k⟫_𝕜 = ⟪b j, v₀⟫_𝕜 * μ j ^ t := by
      simp_rw [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hinner, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm t 2]
  have hterm : (‖⟪b i₀, v₀⟫_𝕜‖ * ‖μ i₀‖ ^ t) ^ 2 ≤ ‖(A ^ t).toEuclideanLin v₀‖ ^ 2 := by
    rw [hnorm_sq, mul_pow, ← pow_mul, mul_comm t 2]
    refine Finset.single_le_sum (f := fun j : I ↦ ‖⟪b j, v₀⟫_𝕜‖ ^ 2 * ‖μ j‖ ^ (2 * t))
      (fun j _ ↦ mul_nonneg (sq_nonneg ‖⟪b j, v₀⟫_𝕜‖) (pow_nonneg (norm_nonneg (μ j)) (2 * t)))
      (Finset.mem_univ i₀)
  have hle : ‖⟪b i₀, v₀⟫_𝕜‖ * ‖μ i₀‖ ^ t ≤ ‖(A ^ t).toEuclideanLin v₀‖ :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
      (norm_nonneg _)).1 hterm
  have hpos : 0 < ‖⟪b i₀, v₀⟫_𝕜‖ * ‖μ i₀‖ ^ t :=
    mul_pos (norm_pos_iff.mpr hc₀) (pow_pos (norm_pos_iff.mpr hμ₀) t)
  exact ⟨norm_pos_iff.mp (hpos.trans_le hle), hle⟩

/-- **Quantitative spectral-ratio convergence bound for power iteration**: if `A` admits an
orthonormal eigenbasis `(b j)_{j ∈ I}` with eigenvalues `μ j`, `μ i₀ ≠ 0`, `‖μ j‖ ≤ μ_sub` for
all `j ≠ i₀`, and `⟪b i₀, v₀⟫_𝕜 ≠ 0`, then for all `t : ℕ`,
`sin θ(v^(t), b i₀) ≤ √(∑ j ≠ i₀, ‖⟪b j, v₀⟫‖^2) / ‖⟪b i₀, v₀⟫‖ * (μ_sub / ‖μ i₀‖) ^ t ≤
  (‖v₀‖ / ‖⟪b i₀, v₀⟫‖) * (μ_sub / ‖μ i₀‖) ^ t`. -/
theorem sin_vecAngle_powerIter_le (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) {v₀ : EuclideanSpace 𝕜 I} {i₀ : I}
    {μ_sub : ℝ} (hμ₀ : μ i₀ ≠ 0) (hμ_sub : 0 ≤ μ_sub) (hsub : ∀ j ≠ i₀, ‖μ j‖ ≤ μ_sub)
    (hc₀ : ⟪b i₀, v₀⟫_𝕜 ≠ 0) (t : ℕ) :
    Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)) ≤
        (Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) / ‖⟪b i₀, v₀⟫_𝕜‖) *
          (μ_sub / ‖μ i₀‖) ^ t ∧
      (Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) / ‖⟪b i₀, v₀⟫_𝕜‖) *
          (μ_sub / ‖μ i₀‖) ^ t ≤
        (‖v₀‖ / ‖⟪b i₀, v₀⟫_𝕜‖) * (μ_sub / ‖μ i₀‖) ^ t := by
  have ⟨hAt_ne, hAt_lb⟩ := pow_apply_ne_zero_of_eigenbasis A b μ hAb hμ₀ hc₀ t
  have hvt_unit : ‖powerIter A v₀ t‖ = 1 := norm_powerIter_eq_one A v₀ hAt_ne
  have hvt_ne : powerIter A v₀ t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hvt_unit
    exact zero_ne_one hvt_unit
  have hvt_ray := powerIter_eq_inv_norm_smul_pow A v₀ hAt_ne
  have hexp := pow_apply_expand A b μ hAb v₀ t
  set y := (A ^ t).toEuclideanLin v₀
  let P := Submodule.span 𝕜 {b i₀}
  have hperp_y : ‖y - P.starProjection y‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2 * ‖μ j‖ ^ (2 * t) := by
    have hpy : P.starProjection y = ⟪b i₀, y⟫_𝕜 • b i₀ :=
      Submodule.starProjection_unit_singleton 𝕜 (b.norm_eq_one i₀) y
    rw [← b.sum_sq_norm_inner_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi0 : ‖⟪b i₀, y - P.starProjection y⟫_𝕜‖ ^ 2 = 0 := by
      rw [hpy, inner_sub_right, inner_smul_right, b.inner_eq_one, mul_one, sub_self,
        norm_zero, zero_pow two_ne_zero]
    rw [hi0, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    rw [hpy, inner_sub_right, inner_smul_right, b.inner_eq_zero hji, mul_zero, sub_zero]
    have hinner : ⟪b j, y⟫_𝕜 = ⟪b j, v₀⟫_𝕜 * μ j ^ t := by
      have hy_exp : y = ∑ k : I, (⟪b k, v₀⟫_𝕜 * μ k ^ t) • b k := hexp
      rw [hy_exp, inner_sum]
      simp_rw [inner_smul_right, b.inner_eq_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hinner, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm t 2]
  have hsin_eq : Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)) =
      ‖y - P.starProjection y‖ / ‖y‖ := by
    rw [Submodule.sin_vecAngle_eq 𝕜 hvt_ne (b.orthonormal.ne_zero i₀), hvt_unit, div_one,
      hvt_ray, map_smul, ← smul_sub, norm_smul, norm_inv, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), inv_mul_eq_div]
  have hnum_sq :
      ‖y - P.starProjection y‖ ^ 2 ≤
        (Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) * μ_sub ^ t) ^ 2 := by
    rw [hperp_y, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← pow_mul, mul_comm t 2, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hle : ‖μ j‖ ^ (2 * t) ≤ μ_sub ^ (2 * t) := by
      rw [pow_mul, pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ t
      exact (sq_le_sq₀ (norm_nonneg _) hμ_sub).2 (hsub j hji)
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  have hnum :
      ‖y - P.starProjection y‖ ≤
        Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) * μ_sub ^ t :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (pow_nonneg hμ_sub _))).1 hnum_sq
  have hμ₀_pos : 0 < ‖μ i₀‖ := norm_pos_iff.mpr hμ₀
  have hc₀_pos : 0 < ‖⟪b i₀, v₀⟫_𝕜‖ := norm_pos_iff.mpr hc₀
  have hfirst :
      Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)) ≤
        (Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) / ‖⟪b i₀, v₀⟫_𝕜‖) *
          (μ_sub / ‖μ i₀‖) ^ t := by
    rw [hsin_eq, div_pow, div_mul_div_comm]
    refine div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hμ_sub t)) hnum
      (mul_pos hc₀_pos (pow_pos hμ₀_pos t)) hAt_lb
  have hsqrt_le : Real.sqrt (∑ j ∈ Finset.univ.erase i₀, ‖⟪b j, v₀⟫_𝕜‖ ^ 2) ≤ ‖v₀‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [← b.sum_sq_norm_inner_right]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
  refine ⟨hfirst, ?_⟩
  have hpow_nn : 0 ≤ (μ_sub / ‖μ i₀‖) ^ t := pow_nonneg (div_nonneg hμ_sub hμ₀_pos.le) t
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le hc₀_pos.le) hpow_nn

/-- When `μ_sub < ‖μ i₀‖`, the sine of the principal angle between `powerIter A v₀ t` and `b i₀`
converges to `0` as `t → ∞`. -/
theorem tendsto_sin_vecAngle_powerIter_zero (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) {v₀ : EuclideanSpace 𝕜 I} {i₀ : I}
    {μ_sub : ℝ} (hμ₀ : μ i₀ ≠ 0) (hμ_sub : 0 ≤ μ_sub) (hgap : μ_sub < ‖μ i₀‖)
    (hsub : ∀ j ≠ i₀, ‖μ j‖ ≤ μ_sub) (hc₀ : ⟪b i₀, v₀⟫_𝕜 ≠ 0) :
    Tendsto (fun t ↦ Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)))
      atTop (𝓝 0) := by
  have hμ₀_pos : 0 < ‖μ i₀‖ := norm_pos_iff.mpr hμ₀
  have hr_nonneg : 0 ≤ μ_sub / ‖μ i₀‖ := div_nonneg hμ_sub hμ₀_pos.le
  have hr_lt : μ_sub / ‖μ i₀‖ < 1 := (div_lt_one hμ₀_pos).mpr hgap
  have hpow : Tendsto (fun t : ℕ ↦ (‖v₀‖ / ‖⟪b i₀, v₀⟫_𝕜‖) * (μ_sub / ‖μ i₀‖) ^ t)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).const_mul (‖v₀‖ / ‖⟪b i₀, v₀⟫_𝕜‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun t ↦ sin_vecAngle_nonneg_local (powerIter A v₀ t) (b i₀)) fun t ↦ ?_
  have hle := sin_vecAngle_powerIter_le A b μ hAb hμ₀ hμ_sub hsub hc₀ t
  exact hle.1.trans hle.2

/-- When `μ_sub < ‖μ i₀‖`, the phase-aligned vector distance between `powerIter A v₀ t` and the
unit eigenvector `b i₀` converges to `0` as `t → ∞`. -/
theorem tendsto_powerIter_sub_phase_eigenvector_zero (A : Matrix I I 𝕜)
    (b : OrthonormalBasis I 𝕜 (EuclideanSpace 𝕜 I)) (μ : I → 𝕜)
    (hAb : ∀ j, A.toEuclideanLin (b j) = μ j • b j) {v₀ : EuclideanSpace 𝕜 I} {i₀ : I}
    {μ_sub : ℝ} (hμ₀ : μ i₀ ≠ 0) (hμ_sub : 0 ≤ μ_sub) (hgap : μ_sub < ‖μ i₀‖)
    (hsub : ∀ j ≠ i₀, ‖μ j‖ ≤ μ_sub) (hc₀ : ⟪b i₀, v₀⟫_𝕜 ≠ 0) :
    Tendsto (fun t ↦
        ‖powerIter A v₀ t -
          ((⟪b i₀, powerIter A v₀ t⟫_𝕜 / (‖⟪b i₀, powerIter A v₀ t⟫_𝕜‖ : 𝕜)) • b i₀)‖)
      atTop (𝓝 0) := by
  have hsin := tendsto_sin_vecAngle_powerIter_zero A b μ hAb hμ₀ hμ_sub hgap hsub hc₀
  have hbound : ∀ t : ℕ,
      ‖powerIter A v₀ t -
          ((⟪b i₀, powerIter A v₀ t⟫_𝕜 / (‖⟪b i₀, powerIter A v₀ t⟫_𝕜‖ : 𝕜)) • b i₀)‖ ≤
        Real.sqrt 2 * Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)) := by
    intro t
    have hAt_ne : (A ^ t).toEuclideanLin v₀ ≠ 0 :=
      (pow_apply_ne_zero_of_eigenbasis A b μ hAb hμ₀ hc₀ t).1
    have hvt_unit : ‖powerIter A v₀ t‖ = 1 := norm_powerIter_eq_one A v₀ hAt_ne
    have hvt_ne : powerIter A v₀ t ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hvt_unit
      exact zero_ne_one hvt_unit
    set vt := powerIter A v₀ t
    set β : 𝕜 := ⟪b i₀, vt⟫_𝕜
    set P := Submodule.span 𝕜 {b i₀}
    have hpy : P.starProjection vt = β • b i₀ :=
      Submodule.starProjection_unit_singleton 𝕜 (b.norm_eq_one i₀) vt
    have hsin_eq : Real.sin (Submodule.vecAngle 𝕜 vt (b i₀)) = ‖vt - β • b i₀‖ := by
      rw [Submodule.sin_vecAngle_eq 𝕜 hvt_ne (b.orthonormal.ne_zero i₀), hvt_unit, div_one, hpy]
    have horth : ⟪vt - β • b i₀, b i₀⟫_𝕜 = 0 := by
      rw [inner_sub_left, inner_smul_left, ← inner_conj_symm vt (b i₀)]
      change starRingEnd 𝕜 β - starRingEnd 𝕜 β * ⟪b i₀, b i₀⟫_𝕜 = 0
      rw [b.inner_eq_one, mul_one, sub_self]
    have hnorm_split : ‖vt - β • b i₀‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
      have hsum : (vt - β • b i₀) + β • b i₀ = vt := sub_add_cancel vt (β • b i₀)
      have horth_scaled : ⟪vt - β • b i₀, β • b i₀⟫_𝕜 = 0 := by
        rw [inner_smul_right, horth, mul_zero]
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
        (vt - β • b i₀) (β • b i₀) horth_scaled
      rw [hsum, hvt_unit, one_mul, norm_smul, b.norm_eq_one i₀, mul_one, ← sq, ← sq] at hpyth
      exact hpyth.symm
    have hβ_le : ‖β‖ ≤ 1 := by
      have hsq : ‖β‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖vt - β • b i₀‖]
      exact (sq_le_sq₀ (norm_nonneg β) zero_le_one).1 hsq
    set phase : 𝕜 := β / (‖β‖ : 𝕜)
    have hphase_norm_le : ‖phase‖ ≤ 1 := by
      by_cases hβ0 : β = 0
      · simp [phase, hβ0]
      · have hnorm_ne : (‖β‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hβ0
        rw [show phase = β / (‖β‖ : 𝕜) from rfl, norm_div, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _), div_self hnorm_ne]
    have hphase_inner : RCLike.re ⟪vt, phase • b i₀⟫_𝕜 = ‖β‖ := by
      rw [inner_smul_right]
      by_cases hβ0 : β = 0
      · simp [phase, hβ0]
      · have hnorm_ne : (‖β‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ0)
        have hconj : ⟪vt, b i₀⟫_𝕜 = starRingEnd 𝕜 β := (inner_conj_symm vt (b i₀)).symm
        have hmul : ⟪vt, b i₀⟫_𝕜 * phase = (((‖β‖ : ℝ)) : 𝕜) := by
          rw [hconj, show phase = β / (‖β‖ : 𝕜) from rfl, ← mul_div_assoc, RCLike.conj_mul,
            sq, mul_div_cancel_right₀ _ hnorm_ne]
        rw [mul_comm, hmul, RCLike.ofReal_re]
    have hdist_sq : ‖vt - phase • b i₀‖ ^ 2 ≤ 2 - 2 * ‖β‖ := by
      rw [norm_sub_sq (𝕜 := 𝕜) vt (phase • b i₀), hvt_unit, one_pow, hphase_inner,
        norm_smul, b.norm_eq_one i₀, mul_one]
      nlinarith [sq_nonneg ‖phase‖, norm_nonneg phase, hphase_norm_le]
    have htwo_sub : 2 - 2 * ‖β‖ ≤ 2 * ‖vt - β • b i₀‖ ^ 2 := by
      have h1 : 1 - ‖β‖ ^ 2 = ‖vt - β • b i₀‖ ^ 2 := by linarith
      have h2 : 1 - ‖β‖ ≤ 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β, hβ_le]
      linarith
    have hfinal_sq : ‖vt - phase • b i₀‖ ^ 2 ≤ (Real.sqrt 2 * ‖vt - β • b i₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      exact hdist_sq.trans htwo_sub
    rw [← hsin_eq] at hfinal_sq
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (sin_vecAngle_nonneg_local vt (b i₀)))).1 hfinal_sq
  have hlim :
      Tendsto (fun t ↦ Real.sqrt 2 * Real.sin (Submodule.vecAngle 𝕜 (powerIter A v₀ t) (b i₀)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using hsin.const_mul (Real.sqrt 2)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end PowerIteration

/-! ### 3. Orthogonal Subspace Iteration, Invariant Fixed Points, and Rayleigh Trace Ascent -/

section SubspaceIteration

section Defs

variable {n r : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Orthogonal subspace iteration generated by `(G, W₀)`:
`subspaceIter G W₀ 0 = W₀` and `subspaceIter G W₀ (t + 1) = mgsQRQ (G * subspaceIter G W₀ t)`. -/
@[expose]
noncomputable def subspaceIter (G : Matrix (Fin n) (Fin n) 𝕜) (W₀ : Matrix (Fin n) (Fin r) 𝕜) :
    ℕ → Matrix (Fin n) (Fin r) 𝕜
  | 0 => W₀
  | t + 1 => mgsQRQ (G * subspaceIter G W₀ t)

/-- Initial iterate `subspaceIter G W₀ 0 = W₀`. -/
@[simp, grind =]
theorem subspaceIter_zero (G : Matrix (Fin n) (Fin n) 𝕜) (W₀ : Matrix (Fin n) (Fin r) 𝕜) :
    subspaceIter G W₀ 0 = W₀ := rfl

/-- Step recurrence `subspaceIter G W₀ (t + 1) = mgsQRQ (G * subspaceIter G W₀ t)`. -/
@[simp, grind =]
theorem subspaceIter_succ (G : Matrix (Fin n) (Fin n) 𝕜) (W₀ : Matrix (Fin n) (Fin r) 𝕜)
    (t : ℕ) :
    subspaceIter G W₀ (t + 1) = mgsQRQ (G * subspaceIter G W₀ t) := rfl

end Defs

section RealTheory

private lemma posSemidef_one_sub_mul_transpose_of_isOrthonormalCols {n r : ℕ}
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols) :
    (1 - W * Wᵀ).PosSemidef := by
  have hgram : Wᵀ * W = 1 := Matrix.isOrthonormalCols_iff.mp hW
  have hidemp : (1 - W * Wᵀ)ᵀ * (1 - W * Wᵀ) = 1 - W * Wᵀ := by
    calc (1 - W * Wᵀ)ᵀ * (1 - W * Wᵀ)
        = (1 - W * Wᵀ) * (1 - W * Wᵀ) := by
          simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
            Matrix.transpose_transpose]
      _ = 1 - W * Wᵀ - W * Wᵀ + W * (Wᵀ * W) * Wᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - W * Wᵀ := by rw [hgram, Matrix.mul_one]; abel
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (1 - W * Wᵀ)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hidemp] at hpsd
  exact hpsd

private lemma trace_mul_nonneg_of_posSemidef {r : ℕ} {H S : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.PosSemidef) (hS : S.PosSemidef) : 0 ≤ (H * S).trace := by
  classical
  have hspec := hH.isHermitian.spectral_theorem
  let U : Matrix (Fin r) (Fin r) ℝ := hH.isHermitian.eigenvectorUnitary
  let d : Fin r → ℝ := hH.isHermitian.eigenvalues
  have hS_conj : (Uᵀ * S * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same U
  have htr : (H * S).trace = ∑ i : Fin r, d i * (Uᵀ * S * U) i i := by
    conv_lhs => enter [1]; rw [hspec]
    have hspec' :
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ) hH.isHermitian.eigenvectorUnitary)
          (Matrix.diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues)) =
            U * Matrix.diagonal d * Uᵀ := by
      simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
      rfl
    rw [hspec']
    calc (U * Matrix.diagonal d * Uᵀ * S).trace
        = (U * (Matrix.diagonal d * Uᵀ * S)).trace := by simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal d * (Uᵀ * S * U)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin r, d i * (Uᵀ * S * U) i i := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hH.eigenvalues_nonneg i) hS_conj.diag_nonneg

/-- For every `X : Matrix (Fin m) (Fin n) ℝ`, `η > 0`, and `q : ℕ`, the shifted Gram matrix
`1 + η • (Xᵀ * X) ^ q` is symmetric positive definite. -/
theorem posDef_one_add_smul_transpose_mul_self_pow {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {η : ℝ} (hη : 0 < η) (q : ℕ) :
    (1 + η • (Xᵀ * X) ^ q).PosDef := by
  have hS : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact Matrix.PosDef.one.add_posSemidef ((hS.pow q).smul hη.le)

/-- If `W : Matrix (Fin n) (Fin r) ℝ` has orthonormal columns and `G : Matrix (Fin n) (Fin n) ℝ`
is positive definite, then `G * W` has full column rank (`Function.Injective (G * W).mulVec`). -/
theorem IsOrthonormalCols.mulVec_injective_of_posDef {n r : ℕ}
    {W : Matrix (Fin n) (Fin r) ℝ} (hW : W.IsOrthonormalCols)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    Function.Injective (G * W).mulVec := by
  intro x y hxy
  have hWx : G *ᵥ (W *ᵥ x) = G *ᵥ (W *ᵥ y) := by
    simpa only [Matrix.mulVec_mulVec] using hxy
  exact hW.mulVec_injective (hG.mulVec_injective hWx)

/-- If `G` is symmetric positive definite and `W₀` has orthonormal columns, then every subspace
iterate `subspaceIter G W₀ t` has orthonormal columns. -/
theorem subspaceIter_isOrthonormalCols {n r : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols) (t : ℕ) :
    (subspaceIter G W₀ t).IsOrthonormalCols := by
  induction t with
  | zero => exact hW₀
  | succ t ih => exact mgsQRQ_isOrthonormalCols (ih.mulVec_injective_of_posDef hG)

/-- **Invariant-subspace preservation under one step of subspace iteration**: if `W₀ᵀ * W₀ = 1`
and `G * W₀ = W₀ * B` with `IsUnit B`, then `W¹ := subspaceIter G W₀ 1` satisfies:
`W¹.IsOrthonormalCols`, `W¹ = W₀ * (B * (mgsQRR (G * W₀))⁻¹)`,
`B * (mgsQRR (G * W₀))⁻¹ ∈ Matrix.orthogonalGroup (Fin r) ℝ`,
`LinearMap.range W¹.mulVecLin = LinearMap.range W₀.mulVecLin`, and
`(W¹ᵀ * G * W¹).trace = (W₀ᵀ * G * W₀).trace`. -/
theorem subspaceIter_one_eq_mul_of_invariant {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin n) (Fin r) ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hW₀ : W₀.IsOrthonormalCols) (hB : IsUnit B) (hinv : G * W₀ = W₀ * B) :
    let W₁ := subspaceIter G W₀ 1
    let R := mgsQRR (G * W₀)
    let U := B * R⁻¹
    W₁.IsOrthonormalCols ∧
      W₁ = W₀ * U ∧
      U ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      LinearMap.range W₁.mulVecLin = LinearMap.range W₀.mulVecLin ∧
      (W₁ᵀ * G * W₁).trace = (W₀ᵀ * G * W₀).trace := by
  intro W₁ R U
  have hGW_inj : Function.Injective (G * W₀).mulVec := by
    rw [hinv]
    intro x y hxy
    have hBx : B *ᵥ x = B *ᵥ y := hW₀.mulVec_injective (by simpa [Matrix.mulVec_mulVec] using hxy)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hB) hBx
  have hW₁_orth : W₁.IsOrthonormalCols := mgsQRQ_isOrthonormalCols hGW_inj
  have hR_unit : IsUnit R := isUnit_mgsQRR hGW_inj
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_unit
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hQR : G * W₀ = W₁ * R := mgsQR_eq_mul (G * W₀)
  have hW₁_eq : W₁ = W₀ * U := by
    calc
      W₁ = W₁ * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
      _ = (W₁ * R) * R⁻¹ := by rw [Matrix.mul_assoc]
      _ = (G * W₀) * R⁻¹ := by rw [← hQR]
      _ = (W₀ * B) * R⁻¹ := by rw [hinv]
      _ = W₀ * U := by rw [Matrix.mul_assoc]
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    calc
      Uᵀ * U = Uᵀ * (W₀ᵀ * W₀) * U := by
        rw [Matrix.isOrthonormalCols_iff.mp hW₀, Matrix.mul_one]
      _ = (W₀ * U)ᵀ * (W₀ * U) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W₁ᵀ * W₁ := by rw [← hW₁_eq]
      _ = 1 := Matrix.isOrthonormalCols_iff.mp hW₁_orth
  have hU_mul : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hU_orth
  have hrange : LinearMap.range W₁.mulVecLin = LinearMap.range W₀.mulVecLin := by
    have h1 : LinearMap.range W₁.mulVecLin = LinearMap.range (G * W₀).mulVecLin :=
      range_mgsQRQ_eq hGW_inj
    rw [h1, hinv, Matrix.mulVecLin_mul, LinearMap.range_comp]
    have hBsurj : Function.Surjective B.mulVecLin := fun v ↦
      ⟨B⁻¹ *ᵥ v, by
        change B *ᵥ (B⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB_det, Matrix.one_mulVec]⟩
    rw [LinearMap.range_eq_top.mpr hBsurj, Submodule.map_top]
  have htrace : (W₁ᵀ * G * W₁).trace = (W₀ᵀ * G * W₀).trace := by
    rw [hW₁_eq, Matrix.transpose_mul]
    calc
      (Uᵀ * W₀ᵀ * G * (W₀ * U)).trace
          = (Uᵀ * (W₀ᵀ * G * W₀ * U)).trace := by simp only [Matrix.mul_assoc]
      _ = (W₀ᵀ * G * W₀ * U * Uᵀ).trace := Matrix.trace_mul_comm Uᵀ (W₀ᵀ * G * W₀ * U)
      _ = ((W₀ᵀ * G * W₀) * (U * Uᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = (W₀ᵀ * G * W₀).trace := by rw [hU_mul, Matrix.mul_one]
  exact ⟨hW₁_orth, hW₁_eq, hU_orth, hrange, htrace⟩

/-- **Exact fixed-point theorem for positive-diagonal invariant columns**: if `W₀` has
orthonormal columns and `G * W₀ = W₀ * Matrix.diagonal γ` with `∀ j, 0 < γ j`, then
`subspaceIter G W₀ t = W₀` for every `t : ℕ`. -/
theorem subspaceIter_one_eq_self_of_diagonal {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {W₀ : Matrix (Fin n) (Fin r) ℝ} {γ : Fin r → ℝ}
    (hW₀ : W₀.IsOrthonormalCols) (hγ : ∀ j, 0 < γ j)
    (hdiag : G * W₀ = W₀ * Matrix.diagonal γ) :
    ∀ t : ℕ, subspaceIter G W₀ t = W₀ := by
  have hstep : subspaceIter G W₀ 1 = W₀ := by
    have hW₀_gram : W₀ᵀ * W₀ = 1 := Matrix.isOrthonormalCols_iff.mp hW₀
    have hcol : ∀ (c : ℕ) (hc : c < r),
        mgsColRes (G * W₀) c =
          γ ⟨c, hc⟩ • WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩) ∧
        mgsColVec (G * W₀) c =
          WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩) := by
      intro c
      induction c using Nat.strong_induction_on with
      | ind c ih =>
        intro hc
        have hprev : ∀ s : Fin c,
            mgsColVec (G * W₀) s =
              WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨s, s.isLt.trans hc⟩) :=
          fun s ↦ (ih s s.isLt (s.isLt.trans hc)).2
        have horth_prev : Orthonormal ℝ (fun s : Fin c ↦ mgsColVec (G * W₀) s) := by
          refine ⟨fun s ↦ ?_, fun {a b} hab ↦ ?_⟩
          · dsimp only
            rw [hprev s]
            have hnorm_sq : ‖WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨s, s.isLt.trans hc⟩)‖ ^ 2 =
                1 := by
              have hent := congrFun (congrFun hW₀_gram ⟨s, s.isLt.trans hc⟩) ⟨s, s.isLt.trans hc⟩
              simpa only [EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs, ← sq] using hent
            nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨s, s.isLt.trans hc⟩))]
          · dsimp only
            rw [hprev a, hprev b]
            have hne : (⟨a, a.isLt.trans hc⟩ : Fin r) ≠ ⟨b, b.isLt.trans hc⟩ :=
              fun heq ↦ hab (Fin.ext (congrArg (Fin.val : Fin r → ℕ) heq))
            have hent := congrFun (congrFun hW₀_gram ⟨a, a.isLt.trans hc⟩) ⟨b, b.isLt.trans hc⟩
            simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm,
              Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne] using hent
        have hpad : mgsPaddedCol (G * W₀) c =
            γ ⟨c, hc⟩ • WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩) := by
          ext i
          have hent := congrFun (congrFun hdiag i) ⟨c, hc⟩
          simp only [Matrix.mul_diagonal] at hent
          simpa [mgsPaddedCol_of_lt (G * W₀) hc, mul_comm] using hent
        have horth_wc : ∀ s : Fin c,
            inner ℝ (mgsColVec (G * W₀) s) (mgsPaddedCol (G * W₀) c) = 0 := by
          intro s
          rw [hprev s, hpad, inner_smul_right]
          have hne : (⟨s, s.isLt.trans hc⟩ : Fin r) ≠ ⟨c, hc⟩ :=
            fun heq ↦ s.isLt.ne (congrArg (Fin.val : Fin r → ℕ) heq)
          have hent := congrFun (congrFun hW₀_gram ⟨s, s.isLt.trans hc⟩) ⟨c, hc⟩
          have hinner :
              inner ℝ (WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨s, s.isLt.trans hc⟩))
                (WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩)) = 0 := by
            simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm,
              Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne] using hent
          rw [hinner, mul_zero]
        have hres_eq : mgsColRes (G * W₀) c = mgsPaddedCol (G * W₀) c := by
          rw [mgsColRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum]
          have hsum0 : ∑ s : Fin c,
              InnerProductSpace.mgsCoeff ℝ (fun k : Fin c ↦ mgsColVec (G * W₀) k)
                (mgsPaddedCol (G * W₀) c) s • mgsColVec (G * W₀) s = 0 := by
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            rw [InnerProductSpace.mgsCoeff_eq_inner_of_pairwise_orthogonal horth_prev.2 _ s,
              horth_wc s, zero_smul]
          rw [hsum0, sub_zero]
        have hres_formula : mgsColRes (G * W₀) c =
            γ ⟨c, hc⟩ • WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩) :=
          hres_eq.trans hpad
        have hw_unit : ‖WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩)‖ = 1 := by
          have hent := congrFun (congrFun hW₀_gram ⟨c, hc⟩) ⟨c, hc⟩
          have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩)‖ ^ 2 = 1 := by
            simpa only [EuclideanSpace.norm_sq_eq, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs, ← sq] using hent
          nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩))]
        have hnorm_res : ‖mgsColRes (G * W₀) c‖ = γ ⟨c, hc⟩ := by
          rw [hres_formula, norm_smul, Real.norm_eq_abs, abs_of_pos (hγ ⟨c, hc⟩), hw_unit,
            mul_one]
        have hvec_eq : mgsColVec (G * W₀) c = WithLp.toLp 2 (fun i : Fin n ↦ W₀ i ⟨c, hc⟩) := by
          rw [mgsColVec_eq_inv_norm_smul_mgsColRes, hnorm_res, hres_formula]
          exact inv_smul_smul₀ (hγ ⟨c, hc⟩).ne' _
        exact ⟨hres_formula, hvec_eq⟩
    ext i j
    change mgsQRQ (G * W₀) i j = W₀ i j
    rw [mgsQRQ_apply, (hcol j j.isLt).2]
  intro t
  induction t with
  | zero => exact subspaceIter_zero G W₀
  | succ t ih =>
    rw [subspaceIter_succ, ih]
    exact hstep

/-- **Cauchy–Schwarz trace inequality for one step of orthogonal subspace iteration**: if `G` is
real positive semidefinite and `G * W₀` has full column rank, then setting
`W₁ := subspaceIter G W₀ 1` and `M := W₁ᵀ * W₀`,
`((W₀ᵀ * G * W₀).trace) ^ 2 ≤ (Mᵀ * (W₁ᵀ * G * W₁) * M).trace * (W₀ᵀ * G * W₀).trace`. -/
theorem subspaceIter_rayleigh_cauchy_schwarz {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef) {W₀ : Matrix (Fin n) (Fin r) ℝ}
    (hGW₀ : Function.Injective (G * W₀).mulVec) :
    let W₁ := subspaceIter G W₀ 1
    let M := W₁ᵀ * W₀
    (W₀ᵀ * G * W₀).trace ^ 2 ≤ (Mᵀ * (W₁ᵀ * G * W₁) * M).trace * (W₀ᵀ * G * W₀).trace := by
  intro W₁ M
  classical
  open scoped Matrix.Norms.Frobenius in
  have hW₁_gram : W₁ᵀ * W₁ = 1 := Matrix.isOrthonormalCols_iff.mp (mgsQRQ_isOrthonormalCols hGW₀)
  have hQR : G * W₀ = W₁ * mgsQRR (G * W₀) := mgsQR_eq_mul (G * W₀)
  have hproj : W₁ * W₁ᵀ * (G * W₀) = G * W₀ := by
    calc W₁ * W₁ᵀ * (G * W₀)
        = W₁ * (W₁ᵀ * (W₁ * mgsQRR (G * W₀))) := by
          conv_lhs => enter [2]; rw [hQR]
          simp only [Matrix.mul_assoc]
      _ = W₁ * ((W₁ᵀ * W₁) * mgsQRR (G * W₀)) := by simp only [Matrix.mul_assoc]
      _ = G * W₀ := by rw [hW₁_gram, Matrix.one_mul, ← hQR]
  let U : Matrix (Fin n) (Fin n) ℝ := hG.isHermitian.eigenvectorUnitary
  let sqrtD : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ Real.sqrt (hG.isHermitian.eigenvalues i))
  let S : Matrix (Fin n) (Fin n) ℝ := U * sqrtD * Uᵀ
  have hU_left : Uᵀ * U = 1 := by
    have hmul := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
    simpa only [U, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmul
  have hS_symm : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsqrt_t : sqrtDᵀ = sqrtD := Matrix.diagonal_transpose _
    rw [hsqrt_t]
  have hS_sq : S * S = G := by
    have hdiag : sqrtD * sqrtD = Matrix.diagonal hG.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
    calc S * S = U * sqrtD * (Uᵀ * U) * sqrtD * Uᵀ := by simp only [S, Matrix.mul_assoc]
      _ = U * (sqrtD * sqrtD) * Uᵀ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G := by
          rw [hdiag]
          conv_rhs => rw [hG.isHermitian.spectral_theorem]
          simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id]
          rfl
  let A : Matrix (Fin n) (Fin r) ℝ := S * (W₁ * M)
  let B : Matrix (Fin n) (Fin r) ℝ := S * W₀
  have hinner : ⟪A, B⟫_ℝ = (W₀ᵀ * G * W₀).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, A, B, Matrix.transpose_mul, hS_symm,
      Matrix.mul_assoc]
    rw [show Mᵀ * (W₁ᵀ * (S * (S * W₀))) = Mᵀ * (W₁ᵀ * (G * W₀)) by
        rw [← Matrix.mul_assoc S, hS_sq]]
    rw [show Mᵀ * (W₁ᵀ * (G * W₀)) = W₀ᵀ * (W₁ * W₁ᵀ * (G * W₀)) by
        simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
      hproj, ← Matrix.mul_assoc W₀ᵀ]
  have hnormA : ⟪A, A⟫_ℝ = (Mᵀ * (W₁ᵀ * G * W₁) * M).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, A, Matrix.transpose_mul, hS_symm,
      Matrix.mul_assoc]
    rw [show Mᵀ * (W₁ᵀ * (S * (S * (W₁ * M)))) = Mᵀ * (W₁ᵀ * (G * (W₁ * M))) by
      rw [← Matrix.mul_assoc S, hS_sq]]
  have hnormB : ⟪B, B⟫_ℝ = (W₀ᵀ * G * W₀).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, B, Matrix.transpose_mul, hS_symm,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S, hS_sq, ← Matrix.mul_assoc W₀ᵀ]
  have hcs := real_inner_mul_inner_self_le A B
  rw [← sq, hinner, hnormA, hnormB] at hcs
  exact hcs

/-- **One-step Rayleigh trace ascent for orthogonal subspace iteration**: if `G` is real positive
semidefinite, `W₀` has orthonormal columns, and `G * W₀` has full column rank, then
`(W₀ᵀ * G * W₀).trace ≤ (W₁ᵀ * G * W₁).trace` for `W₁ := subspaceIter G W₀ 1`. -/
theorem trace_subspaceIter_one_le {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    {W₀ : Matrix (Fin n) (Fin r) ℝ} (hW₀ : W₀.IsOrthonormalCols)
    (hGW₀ : Function.Injective (G * W₀).mulVec) :
    (W₀ᵀ * G * W₀).trace ≤ ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace := by
  set W₁ := subspaceIter G W₀ 1
  set M := W₁ᵀ * W₀
  set H := W₁ᵀ * G * W₁
  have hH_psd : H.PosSemidef := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same W₁
  have hW₀_psd : (W₀ᵀ * G * W₀).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.conjTranspose_mul_mul_same W₀
  have htr_W₀_nn : 0 ≤ (W₀ᵀ * G * W₀).trace := hW₀_psd.trace_nonneg
  have htr_H_nn : 0 ≤ H.trace := hH_psd.trace_nonneg
  rcases htr_W₀_nn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact htr_H_nn
  · have hproj_psd : (1 - M * Mᵀ).PosSemidef := by
      have hmid : 1 - M * Mᵀ = W₁ᵀ * (1 - W₀ * W₀ᵀ) * W₁ := by
        have hW₁_gram : W₁ᵀ * W₁ = 1 :=
          Matrix.isOrthonormalCols_iff.mp (mgsQRQ_isOrthonormalCols hGW₀)
        calc 1 - M * Mᵀ = W₁ᵀ * W₁ - W₁ᵀ * (W₀ * W₀ᵀ) * W₁ := by
              simp only [M, Matrix.transpose_mul, Matrix.transpose_transpose, hW₁_gram,
                Matrix.mul_assoc]
          _ = W₁ᵀ * (1 - W₀ * W₀ᵀ) * W₁ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [hmid]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_one_sub_mul_transpose_of_isOrthonormalCols hW₀).conjTranspose_mul_mul_same W₁
    have htr_diff : 0 ≤ (H * (1 - M * Mᵀ)).trace :=
      trace_mul_nonneg_of_posSemidef hH_psd hproj_psd
    have htr_M : (Mᵀ * H * M).trace ≤ H.trace := by
      have hid : H.trace - (Mᵀ * H * M).trace = (H * (1 - M * Mᵀ)).trace := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
        congr 1
        rw [Matrix.mul_assoc Mᵀ H M, Matrix.trace_mul_comm Mᵀ (H * M)]
        simp only [Matrix.mul_assoc]
      linarith
    have hcs := subspaceIter_rayleigh_cauchy_schwarz hG hGW₀
    dsimp only at hcs
    have hmul_le : (W₀ᵀ * G * W₀).trace ^ 2 ≤ H.trace * (W₀ᵀ * G * W₀).trace :=
      hcs.trans (mul_le_mul_of_nonneg_right htr_M htr_W₀_nn)
    rw [sq] at hmul_le
    exact le_of_mul_le_mul_right hmul_le hpos

end RealTheory

section Witnesses

private lemma fin_two_uniform_isOrthonormalCols :
    (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) / Real.sqrt 2)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b; fin_cases a; fin_cases b
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
    Fin.sum_univ_two]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  nlinarith [hs2]

private lemma fin_two_col_trace_diag (c₀ c₁ d₀ d₁ : ℝ) :
    ((Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then c₀ else c₁)ᵀ *
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then d₀ else d₁) *
      (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then c₀ else c₁)).trace =
      d₀ * c₀ ^ 2 + d₁ * c₁ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.diagonal_apply, ↓reduceIte,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero, zero_add,
    Matrix.of_apply]
  ring

private lemma fin_two_col0_step {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    let s2 := Real.sqrt 2
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / s2
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i ↦ if i = 0 then a else b
    let s := Real.sqrt (a ^ 2 + b ^ 2)
    mgsQRQ (G * W₀) =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then a / s else b / s := by
  intro s2 W₀ G s
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hpad : mgsPaddedCol (G * W₀) 0 =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a / s2 else b / s2) := by
    ext i
    rw [mgsPaddedCol_of_lt (G * W₀) (by decide : 0 < 1)]
    fin_cases i
    · change (G * W₀) 0 0 = a / s2
      simp [G, W₀, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
    · change (G * W₀) 1 0 = b / s2
      simp [G, W₀, Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  have hres : mgsColRes (G * W₀) 0 = mgsPaddedCol (G * W₀) 0 := by
    rw [mgsColRes_def, InnerProductSpace.mgsFinalRes_zero_length]
  have hnorm : ‖mgsColRes (G * W₀) 0‖ = s / s2 := by
    rw [hres, hpad]
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a / s2 else b / s2)‖ ^ 2 =
        (s / s2) ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Real.norm_eq_abs, sq_abs]
      field_simp [hs2_pos.ne']
      nlinarith [hs2_sq, hs_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hcol0 : mgsColVec (G * W₀) 0 =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a / s else b / s) := by
    rw [mgsColVec_eq_inv_norm_smul_mgsColRes, hnorm, hres, hpad]
    ext i
    fin_cases i <;> simp [smul_eq_mul] <;> field_simp [hs2_pos.ne', hs_pos.ne']
  ext i j
  fin_cases j
  change (mgsColVec (G * W₀) 0).ofLp i = _
  rw [hcol0]; rfl

/-- Positive `Fin 2` witness for strict Rayleigh trace ascent and MGS thin QR factorization. -/
theorem exists_subspaceIter_strict_ascent_and_mgsQR_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (W₀ : Matrix (Fin 2) (Fin 1) ℝ)
      (A : Matrix (Fin 2) (Fin 2) ℝ),
      G.PosDef ∧
      W₀.IsOrthonormalCols ∧
      (W₀ᵀ * G * W₀).trace = (3 : ℝ) / 2 ∧
      ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace = (9 : ℝ) / 5 ∧
      (W₀ᵀ * G * W₀).trace < ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace ∧
      Function.Injective A.mulVec ∧
      (mgsQRQ A).IsOrthonormalCols ∧
      (mgsQRR A).IsUpperTriangular ∧
      (∀ j, 0 < mgsQRR A j j) ∧
      A = mgsQRQ A * mgsQRR A := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 1)
  let s2 : ℝ := Real.sqrt 2
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / s2
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG : G.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hW₀ : W₀.IsOrthonormalCols := fin_two_uniform_isOrthonormalCols
  have htr₀ : (W₀ᵀ * G * W₀).trace = (3 : ℝ) / 2 := by
    have htr := fin_two_col_trace_diag (1 / s2) (1 / s2) 2 1
    simp only [ite_self] at htr
    rw [show (W₀ᵀ * G * W₀).trace = 2 * (1 / s2) ^ 2 + 1 * (1 / s2) ^ 2 from htr, div_pow, one_pow,
      hs2_sq]
    norm_num
  have hW₁ : subspaceIter G W₀ 1 =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        if i = 0 then (2 : ℝ) / Real.sqrt 5 else 1 / Real.sqrt 5 := by
    have hstep := fin_two_col0_step (a := 2) (b := 1) (by norm_num)
    rw [show (2 : ℝ) ^ 2 + 1 ^ 2 = 5 by norm_num] at hstep
    simpa [subspaceIter_succ, subspaceIter_zero, G, W₀, s2] using hstep
  have htr₁ : ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace = (9 : ℝ) / 5 := by
    rw [hW₁, fin_two_col_trace_diag ((2 : ℝ) / Real.sqrt 5) (1 / Real.sqrt 5) 2 1, div_pow,
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : x 0 + x 1 = y 0 + y 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 0
    have h1 : x 1 = y 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1
    have hx0 : x 0 = y 0 := by linarith
    ext i
    fin_cases i
    · exact hx0
    · exact h1
  exact ⟨G, W₀, A, hG, hW₀, htr₀, htr₁, by linarith, hA_inj,
    mgsQRQ_isOrthonormalCols hA_inj, isUpperTriangular_mgsQRR A,
    mgsQRR_diag_pos hA_inj, mgsQR_eq_mul A⟩

/-- Sharpness witness for positive-semidefinite hypothesis in Rayleigh trace ascent: for
indefinite `G = diag(1, -2)`, `(subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1 = -7/5 < -1/2`. -/
theorem exists_subspaceIter_indefinite_descent_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (W₀ : Matrix (Fin 2) (Fin 1) ℝ),
      G.IsHermitian ∧
      ¬ G.PosSemidef ∧
      W₀.IsOrthonormalCols ∧
      Function.Injective (G * W₀).mulVec ∧
      ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace < (W₀ᵀ * G * W₀).trace := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 else -2)
  let s2 : ℝ := Real.sqrt 2
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / s2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG_herm : G.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hG_not_psd : ¬ G.PosSemidef := by
    intro hpsd
    have hdiag := hpsd.diag_nonneg (i := (1 : Fin 2))
    simp [G] at hdiag
    norm_num at hdiag
  have hW₀ : W₀.IsOrthonormalCols := fin_two_uniform_isOrthonormalCols
  have hGW₀_inj : Function.Injective (G * W₀).mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.mul_apply, G, W₀,
      Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      one_mul, Matrix.of_apply] at h0
    have h0' : x 0 * (1 / s2) = y 0 * (1 / s2) := by
      have hz : (1 / s2 + 0 * (1 / s2)) = 1 / s2 := by ring
      simpa [hz, mul_comm] using h0
    have hx0 : x 0 = y 0 := mul_right_cancel₀ (div_ne_zero one_ne_zero hs2_pos.ne') h0'
    ext i
    fin_cases i
    exact hx0
  have hW₁ : subspaceIter G W₀ 1 =
      Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        if i = 0 then (1 : ℝ) / Real.sqrt 5 else -2 / Real.sqrt 5 := by
    have hstep := fin_two_col0_step (a := 1) (b := -2) (by norm_num)
    rw [show (1 : ℝ) ^ 2 + (-2 : ℝ) ^ 2 = 5 by norm_num] at hstep
    simpa [subspaceIter_succ, subspaceIter_zero, G, W₀, s2] using hstep
  have htr₀ : (W₀ᵀ * G * W₀).trace = -(1 : ℝ) / 2 := by
    have htr := fin_two_col_trace_diag (1 / s2) (1 / s2) 1 (-2)
    simp only [ite_self] at htr
    rw [show (W₀ᵀ * G * W₀).trace = 1 * (1 / s2) ^ 2 + (-2) * (1 / s2) ^ 2 from htr, div_pow,
      one_pow, hs2_sq]
    norm_num
  have htr₁ : ((subspaceIter G W₀ 1)ᵀ * G * subspaceIter G W₀ 1).trace = -(7 : ℝ) / 5 := by
    rw [hW₁, fin_two_col_trace_diag ((1 : ℝ) / Real.sqrt 5) (-2 / Real.sqrt 5) 1 (-2), div_pow,
      div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨G, W₀, hG_herm, hG_not_psd, hW₀, hGW₀_inj, by linarith⟩

/-- Trailing-eigenvector stagnation witness: for `G = diag(2, 1)` and `W₀ = e₁`, every iterate
satisfies `subspaceIter G W₀ t = W₀` with constant trace `1 < 2`. -/
theorem exists_subspaceIter_trailing_stagnation_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (W₀ : Matrix (Fin 2) (Fin 1) ℝ),
      G.PosDef ∧
      W₀.IsOrthonormalCols ∧
      ∀ t : ℕ,
        subspaceIter G W₀ t = W₀ ∧
        ((subspaceIter G W₀ t)ᵀ * G * subspaceIter G W₀ t).trace = 1 ∧
        ((subspaceIter G W₀ t)ᵀ * G * subspaceIter G W₀ t).trace < G 0 0 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 1)
  let W₀ : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then 0 else 1
  have hG : G.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hW₀ : W₀.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b; fin_cases a; fin_cases b
    simp [W₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : G * W₀ = W₀ * Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, W₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hfixed := subspaceIter_one_eq_self_of_diagonal hW₀ (fun _ ↦ zero_lt_one) hdiag
  refine ⟨G, W₀, hG, hW₀, fun t ↦ ?_⟩
  rw [hfixed t]
  have htr : (W₀ᵀ * G * W₀).trace = 1 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, G, W₀]
  have hG00 : G 0 0 = 2 := by simp [G]
  exact ⟨rfl, htr, by linarith⟩

end Witnesses

end SubspaceIteration

end Matrix
